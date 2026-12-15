//! SMT-LIB2 parser (QF_LRA / QF_LIA / QF_SAT / QF_BV / QF_AX subsets).
//!
//! This implements the parser half of the Phase 4 periphery plus the Phase 5
//! theory front ends. Parsers are the fuzzing surface of the suite, so the
//! reader here is written to fail safely (a typed [`SmtError`]) on malformed
//! or out-of-subset input rather than panicking, and it is paired with a
//! `cargo-fuzz` target under `fuzz/`.
//!
//! ## Supported subset
//!
//! * Commands: `set-logic`, `set-option`, `declare-fun`/`declare-const`,
//!   `assert`, `check-sat`, `check-sat-assuming`, `get-model`, `exit`, and
//!   `push`/`pop`, which scope the declarations and assertions. A script with
//!   several `check-sat` commands gets one answer per query only through
//!   `reference::solve_bv_script`. `define-fun`, `define-sort`, `declare-sort`,
//!   `reset`, `reset-assertions` and `get-value` are errors, not ignored.
//! * Boolean connectives `and or not => xor ite` and comparison `= < <= > >=`.
//!   Strict `<`/`>` are exact: they become strict [`LinConstraint`]s, not their
//!   non-strict counterparts.
//! * Arithmetic `+ - * /` where `*`/`/` take a constant numeric operand, so the term
//!   stays *linear* (QF_LRA). `Int` symbols and `div`/`mod` by constants are lowered by
//!   [`Script::to_dpllt`] instead, which gives integer semantics. [`Script::to_lra`]
//!   rejects `Int` symbols rather than treating them as reals.
//! * Boolean structure over linear atoms (QF_LRA with disjunctions, and QF_LIA) is
//!   lowered by [`Script::to_dpllt`] to a lazy DPLL(T) problem.
//! * Bit vectors (`QF_BV`): `(_ BitVec n)` sorts with `n <= 128`, literals
//!   `#x..`/`#b..`, operators `bvnot bvneg bvand bvor bvxor bvadd bvsub bvmul bvshl
//!   bvlshr bvult concat ((_ extract i j) t)`. Shifts accept a constant or a
//!   variable amount.
//! * Arrays (`QF_AX`): `(Array S T)` sorts, `select`/`store`, and constant
//!   arrays via `((as const (Array S T)) v)`. The element universe is
//!   non-negative 64-bit integers regardless of the declared index/value
//!   sorts.
//!
//! ## Compilation targets
//!
//! * [`Script::to_lra`] flattens a conjunction of linear comparisons into
//!   [`LinConstraint`]s and solves via Fourier–Motzkin (UNSAT, Farkas-certified) and
//!   Simplex (SAT model, re-checked by the kernel). Disjunctions/non-linear terms
//!   yield [`SmtError::Unsupported`].
//! * [`Script::to_bv`] lowers conjunctions of bit-vector equalities/comparisons
//!   for bit-blasting onto the certified CDCL engine.
//! * [`Script::to_array`] lowers ground array equalities for the congruence-
//!   closure engine with its axiom-instance certificates.
//! * [`Script::to_cnf`] Tseitin-encodes a *propositional* formula into a DIMACS-style
//!   [`Problem`] for the CDCL engine (non-arithmetic QF_SAT).

use crate::parsers::Located;
use crate::reference::Problem;
use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::fmt;
use tpt_solver_core::array::{ArrAssertion, ArrayExpr, ElemExpr};
use tpt_solver_core::bv::{BvAssertion, BvFormula, BvTerm};
use tpt_solver_core::bv_ops;
use tpt_solver_core::dpllt::{DptProblem, TheoryAtom};
use tpt_solver_core::lra::LinConstraint;
use tpt_solver_core::rational::Rational;

/// Most symbols a script may declare. Each becomes a solver variable, so this bounds
/// the per-variable allocation, the same limit the DIMACS and MPS parsers enforce.
const MAX_DECLARATIONS: usize = crate::parsers::dimacs::MAX_VARIABLES as usize;

/// Most scopes a single `(push n)` may open. Each opened scope records an event and
/// a checkpoint, so an unbounded count lets one short command allocate without limit
/// (a fuzzer found `(push 22999999999999999)` exhausting 2 GiB).
const MAX_SCOPE_PUSH: usize = 1 << 16;

/// Errors produced while parsing or lowering an SMT-LIB2 script.
#[derive(Debug)]
pub enum SmtError {
    /// A lexical or structural parse failure (unbalanced parentheses, etc.).
    Parse(String),
    /// The input uses a feature outside the supported subset.
    Unsupported(String),
    /// A term had the wrong arity for its operator.
    BadArity(String),
    /// A numeric literal could not be read as an exact rational.
    BadNumber(String),
    /// The script contained no `assert` commands.
    NoAsserts,
    /// The input's s-expression nesting exceeded the parser's depth limit.
    TooDeep,
}

impl fmt::Display for SmtError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SmtError::Parse(s) => write!(f, "SMT-LIB2 parse error: {}", s),
            SmtError::Unsupported(s) => write!(f, "SMT-LIB2 unsupported feature: {}", s),
            SmtError::BadArity(s) => write!(f, "SMT-LIB2 bad arity: {}", s),
            SmtError::BadNumber(s) => write!(f, "SMT-LIB2 bad number: {}", s),
            SmtError::NoAsserts => write!(f, "SMT-LIB2: no asserted formulas"),
            SmtError::TooDeep => write!(f, "SMT-LIB2 parse error: nesting too deep"),
        }
    }
}

impl Error for SmtError {}

// ---------------------------------------------------------------------------
// Tokenizer
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    LParen,
    RParen,
    Atom(String),
}

/// Split `input` into tokens. Each token comes with the 1-based line it starts on,
/// so that a failing command can be reported by line.
/// A token stream with the (line, column) at which each token starts.
type Positions = Vec<(usize, usize)>;

fn tokenize(input: &str) -> Result<(Vec<Tok>, Positions), Located<SmtError>> {
    let bytes: Vec<char> = input.chars().collect();
    let mut line_at = Vec::with_capacity(bytes.len());
    // The 1-based column of every character, counted in characters.
    let mut col_at = Vec::with_capacity(bytes.len());
    let mut line = 1usize;
    let mut col = 1usize;
    for &c in &bytes {
        line_at.push(line);
        col_at.push(col);
        if c == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    let mut toks = Vec::new();
    let mut lines = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        if c == ';' {
            // Line comment: skip to end of line.
            while i < bytes.len() && bytes[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '(' {
            toks.push(Tok::LParen);
            lines.push((line_at[i], col_at[i]));
            i += 1;
            continue;
        }
        if c == ')' {
            toks.push(Tok::RParen);
            lines.push((line_at[i], col_at[i]));
            i += 1;
            continue;
        }
        // An atom: read until whitespace, '(', ')' or ';'.
        let start = i;
        while i < bytes.len() {
            let d = bytes[i];
            if d.is_whitespace() || d == '(' || d == ')' || d == ';' {
                break;
            }
            i += 1;
        }
        if i == start {
            return Err(Located {
                line: line_at[i],
                column: col_at[i],
                error: SmtError::Parse(format!("unexpected character '{}'", c)),
            });
        }
        toks.push(Tok::Atom(bytes[start..i].iter().collect()));
        lines.push((line_at[start], col_at[start]));
    }
    Ok((toks, lines))
}

// ---------------------------------------------------------------------------
// S-expression AST
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum Sexp {
    Atom(String),
    List(Vec<Sexp>),
}

/// Maximum s-expression nesting depth accepted by [`parse_sexps`].
///
/// Every downstream recursive walk (`sexp_to_term`, `linear`, `collect_constraints`,
/// `Encoder::encode`, `bv_term`, `ax_side`, ...) recurses over the `Sexp` tree this
/// function builds, so capping depth here transitively bounds all of them without
/// needing a depth parameter threaded through each one individually. 512 is deep
/// enough for any realistic script while staying well clear of a stack overflow even
/// on a reduced-size thread stack.
const MAX_SEXP_DEPTH: u32 = 512;

fn parse_sexps(toks: &[Tok], pos: &mut usize, depth: u32) -> Result<Vec<Sexp>, SmtError> {
    if depth > MAX_SEXP_DEPTH {
        return Err(SmtError::TooDeep);
    }
    let mut out = Vec::new();
    while *pos < toks.len() {
        match &toks[*pos] {
            Tok::RParen => break,
            Tok::LParen => {
                *pos += 1;
                let list = parse_sexps(toks, pos, depth + 1)?;
                // Consume the matching ')'.
                if *pos >= toks.len() || !matches!(toks[*pos], Tok::RParen) {
                    return Err(SmtError::Parse("unbalanced '('".into()));
                }
                *pos += 1;
                out.push(Sexp::List(list));
            }
            Tok::Atom(a) => {
                out.push(Sexp::Atom(a.clone()));
                *pos += 1;
            }
        }
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Term AST
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Op {
    And,
    Or,
    Not,
    Imp,
    Xor,
    Ite,
    Eq,
    Distinct,
    Le,
    Lt,
    Ge,
    Gt,
    Add,
    Sub,
    Mul,
    Div,
    /// Integer division `div` by a constant (SMT-LIB Euclidean: `t = c*q + r`,
    /// `0 <= r < |c|`). Lowered by `Script::to_dpllt` only.
    IntDiv,
    /// Integer remainder `mod` by a constant. Lowered by `Script::to_dpllt` only.
    Mod,
    // Bit-vector operators (QF_BV subset; see `Script::to_bv`).
    BvNot,
    BvNeg,
    BvAnd,
    BvOr,
    BvXor,
    BvAdd,
    BvSub,
    BvMul,
    /// Logical left shift; the amount must be a constant literal.
    BvShl,
    /// Logical right shift; the amount must be a constant literal.
    BvLShr,
    /// Unsigned less-than.
    BvUlt,
    BvUle,
    BvSle,
    /// Signed less-than.
    BvSlt,
    /// Unsigned division.
    BvUdiv,
    /// Unsigned remainder.
    BvUrem,
    /// Signed division, rounding toward zero.
    BvSdiv,
    /// Signed remainder, with the sign of the dividend.
    BvSrem,
    /// Signed modulus, with the sign of the divisor.
    BvSmod,
    Concat,
    Select,
    Store,
    Other,
}

/// An extraction with its inclusive bit range `hi..=lo`, from the indexed
/// operator form `((_ extract i j) t)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ExtractRange {
    pub hi: u32,
    pub lo: u32,
}

#[derive(Debug, Clone)]
pub(crate) enum Term {
    Bool(bool),
    Num(Rational),
    /// A bit-vector constant with its width (from `#x..` / `#b..` literals).
    BvLit(u128, u8),
    Sym(String),
    App(Op, Vec<Term>),
    /// `((_ extract hi lo) t)` — carries the bit range Op cannot.
    Extract(ExtractRange, Box<Term>),
    /// `((as const (Array S T)) v)` — the all-`v` constant array.
    ConstArray(Box<Term>),
    /// `((_ rotate_left i) t)` and the other indexed bit-vector operators,
    /// which carry a numeral that `Op` cannot.
    Indexed(IndexedBv, Box<Term>),
}

/// An indexed bit-vector operator: its numeral is the rotation or extension
/// amount.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum IndexedBv {
    RotateLeft(u32),
    RotateRight(u32),
    ZeroExtend(u32),
    SignExtend(u32),
}

fn op_from_str(s: &str) -> Option<Op> {
    Some(match s {
        "and" => Op::And,
        "or" => Op::Or,
        "not" => Op::Not,
        "=>" => Op::Imp,
        "xor" => Op::Xor,
        "ite" => Op::Ite,
        "=" => Op::Eq,
        "distinct" => Op::Distinct,
        "<=" => Op::Le,
        "<" => Op::Lt,
        ">=" => Op::Ge,
        ">" => Op::Gt,
        "+" => Op::Add,
        "-" => Op::Sub,
        "*" => Op::Mul,
        "/" => Op::Div,
        "div" => Op::IntDiv,
        "mod" => Op::Mod,
        "bvnot" => Op::BvNot,
        "bvneg" => Op::BvNeg,
        "bvand" => Op::BvAnd,
        "bvor" => Op::BvOr,
        "bvxor" => Op::BvXor,
        "bvadd" => Op::BvAdd,
        "bvsub" => Op::BvSub,
        "bvmul" => Op::BvMul,
        "bvshl" => Op::BvShl,
        "bvlshr" => Op::BvLShr,
        "bvult" => Op::BvUlt,
        "bvule" => Op::BvUle,
        "bvsle" => Op::BvSle,
        "bvslt" => Op::BvSlt,
        "bvudiv" => Op::BvUdiv,
        "bvurem" => Op::BvUrem,
        "bvsdiv" => Op::BvSdiv,
        "bvsrem" => Op::BvSrem,
        "bvsmod" => Op::BvSmod,
        "concat" => Op::Concat,
        "select" => Op::Select,
        "store" => Op::Store,
        _ => return None,
    })
}

fn sexp_to_term(s: &Sexp) -> Result<Term, SmtError> {
    match s {
        Sexp::Atom(a) => Ok(atom_to_term(a)),
        Sexp::List(items) => {
            if items.is_empty() {
                return Err(SmtError::Parse("empty application ()".into()));
            }
            // Indexed / qualified operator forms, whose head is itself a list:
            //   ((_ extract hi lo) t)      — bit-range extraction
            //   ((as const (Array S T)) v) — a constant array
            if let Sexp::List(head) = &items[0] {
                if let Some(Sexp::Atom(tag)) = head.first() {
                    match tag.as_str() {
                        "_" => {
                            if let Some(Sexp::Atom(kind)) = head.get(1) {
                                if kind == "extract" {
                                    let hi = parse_index(head.get(2), 2)?;
                                    let lo = parse_index(head.get(3), 3)?;
                                    if items.len() != 2 {
                                        return Err(SmtError::BadArity(
                                            "extract expects exactly 1 argument".into(),
                                        ));
                                    }
                                    let arg = sexp_to_term(&items[1])?;
                                    return Ok(Term::Extract(
                                        ExtractRange { hi, lo },
                                        Box::new(arg),
                                    ));
                                }
                                let indexed: Option<fn(u32) -> IndexedBv> = match kind.as_str() {
                                    "rotate_left" => Some(IndexedBv::RotateLeft),
                                    "rotate_right" => Some(IndexedBv::RotateRight),
                                    "zero_extend" => Some(IndexedBv::ZeroExtend),
                                    "sign_extend" => Some(IndexedBv::SignExtend),
                                    _ => None,
                                };
                                if let Some(make) = indexed {
                                    let n = parse_index(head.get(2), 2)?;
                                    if items.len() != 2 {
                                        return Err(SmtError::BadArity(format!(
                                            "{} expects exactly 1 argument",
                                            kind
                                        )));
                                    }
                                    let arg = sexp_to_term(&items[1])?;
                                    return Ok(Term::Indexed(make(n), Box::new(arg)));
                                }
                            }
                            return Err(SmtError::Unsupported(format!(
                                "unknown indexed operator {:?}",
                                head
                            )));
                        }
                        "as" => {
                            // ((as const (Array S T)) v): a constant array.
                            let is_const_array =
                                matches!(head.get(1), Some(Sexp::Atom(a)) if a == "const");
                            if is_const_array {
                                if items.len() != 2 {
                                    return Err(SmtError::BadArity(
                                        "const array expects exactly 1 value".into(),
                                    ));
                                }
                                let v = sexp_to_term(&items[1])?;
                                return Ok(Term::ConstArray(Box::new(v)));
                            }
                            return Err(SmtError::Unsupported(format!(
                                "unknown qualified symbol {:?}",
                                head
                            )));
                        }
                        _ => {
                            return Err(SmtError::Unsupported(format!(
                                "unknown application head {:?}",
                                head
                            )))
                        }
                    }
                }
                return Err(SmtError::Parse("application head is not a symbol".into()));
            }
            if let Sexp::Atom(head) = &items[0] {
                // `bvugt` and `bvsgt` are `bvult` and `bvslt` with the operands swapped.
                let swapped = match head.as_str() {
                    "bvugt" => Some(Op::BvUlt),
                    "bvsgt" => Some(Op::BvSlt),
                    "bvuge" => Some(Op::BvUle),
                    "bvsge" => Some(Op::BvSle),
                    _ => None,
                };
                if let Some(op) = swapped {
                    let mut args = Vec::with_capacity(items.len() - 1);
                    for a in &items[1..] {
                        args.push(sexp_to_term(a)?);
                    }
                    if args.len() == 2 {
                        args.swap(0, 1);
                    }
                    return Ok(Term::App(op, args));
                }
                if let Some(op) = op_from_str(head) {
                    let mut args = Vec::with_capacity(items.len() - 1);
                    for a in &items[1..] {
                        args.push(sexp_to_term(a)?);
                    }
                    return Ok(Term::App(op, args));
                }
                // Application of a user-defined symbol to arguments.
                let mut args = Vec::with_capacity(items.len() - 1);
                for a in &items[1..] {
                    args.push(sexp_to_term(a)?);
                }
                return Ok(Term::App(Op::Other, args));
            }
            Err(SmtError::Parse("application head is not a symbol".into()))
        }
    }
}

fn atom_to_term(a: &str) -> Term {
    match a {
        "true" => Term::Bool(true),
        "false" => Term::Bool(false),
        _ => {
            if let Some(lit) = parse_bv_literal(a) {
                return lit;
            }
            if is_numeral(a) {
                match parse_rational(a) {
                    Some(r) => Term::Num(r),
                    None => Term::Sym(a.to_string()),
                }
            } else {
                Term::Sym(a.to_string())
            }
        }
    }
}

/// Parse `#b0101` / `#xAB` bit-vector literals into `(value, width)`.
/// Widths above 128 bits are out of subset (`None`, surfacing as an unknown
/// symbol and later [`SmtError::Unsupported`]).
fn parse_bv_literal(a: &str) -> Option<Term> {
    let (val, width) = match a.strip_prefix("#x") {
        Some(hex) if !hex.is_empty() && hex.len() <= 32 => {
            (u128::from_str_radix(hex, 16).ok()?, (hex.len() * 4) as u8)
        }
        Some(hex) if !hex.is_empty() => return None,
        _ => {
            let bin = a.strip_prefix("#b")?;
            if bin.is_empty() || bin.len() > 128 {
                return None;
            }
            (u128::from_str_radix(bin, 2).ok()?, bin.len() as u8)
        }
    };
    Some(Term::BvLit(val, width))
}

/// Parse a non-negative decimal index used by indexed operators.
fn parse_index(s: Option<&Sexp>, pos: usize) -> Result<u32, SmtError> {
    match s {
        Some(Sexp::Atom(a)) => a
            .parse::<u32>()
            .map_err(|_| SmtError::Parse(format!("bad index at position {}: {:?}", pos, a))),
        _ => Err(SmtError::Parse(format!(
            "missing index at position {}",
            pos
        ))),
    }
}

fn is_numeral(a: &str) -> bool {
    let trimmed = a.strip_prefix('-').unwrap_or(a);
    let trimmed = trimmed.strip_prefix('+').unwrap_or(trimmed);
    if trimmed.is_empty() {
        return false;
    }
    let mut saw_dot = false;
    for ch in trimmed.chars() {
        if ch == '.' {
            if saw_dot {
                return false;
            }
            saw_dot = true;
        } else if !ch.is_ascii_digit() {
            return false;
        }
    }
    true
}

fn parse_rational(a: &str) -> Option<Rational> {
    let (sign, body) = match a.strip_prefix('-') {
        Some(b) => (-1i128, b),
        None => (1, a.strip_prefix('+').unwrap_or(a)),
    };
    let (intpart, fracpart) = match body.split_once('.') {
        Some((i, f)) => (i, Some(f)),
        None => (body, None),
    };
    let intval: i128 = intpart.parse().ok()?;
    let (fracval, scale) = match fracpart {
        Some(f) if !f.is_empty() => {
            let fv: i128 = f.parse().ok()?;
            let flen = f.len() as u32;
            let scl = pow10(flen)?;
            (fv, scl)
        }
        _ => (0, 1),
    };
    let num = sign.checked_mul(intval.checked_mul(scale)?.checked_add(fracval)?)?;
    Rational::new(num, scale)
}

fn pow10(n: u32) -> Option<i128> {
    let mut v = 1i128;
    for _ in 0..n {
        v = v.checked_mul(10)?;
    }
    Some(v)
}

// ---------------------------------------------------------------------------
// Script
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum Sort {
    Bool,
    Real,
    Int,
    /// `(_ BitVec n)` with `n <= 128`.
    BitVec(u32),
    /// `(Array S T)` — element universe is the suite's `u64` regardless of S/T
    /// (a documented limitation of the QF_AX subset).
    Array,
}

fn parse_sort(s: &Sexp) -> Option<Sort> {
    match s {
        Sexp::Atom(a) => match a.as_str() {
            "Bool" => Some(Sort::Bool),
            "Real" => Some(Sort::Real),
            "Int" => Some(Sort::Int),
            _ => None,
        },
        Sexp::List(items) => {
            // (_ BitVec n)
            if matches!(items.first(), Some(Sexp::Atom(a)) if a == "_") {
                if let (Some(Sexp::Atom(k)), Some(Sexp::Atom(w))) = (items.get(1), items.get(2)) {
                    if k == "BitVec" {
                        return w.parse::<u32>().ok().map(Sort::BitVec);
                    }
                }
                return None;
            }
            // (Array S T)
            if matches!(items.first(), Some(Sexp::Atom(a)) if a == "Array") && items.len() == 3 {
                return Some(Sort::Array);
            }
            None
        }
    }
}

#[derive(Debug, Clone)]
struct Decl {
    name: String,
    sort: Sort,
}

/// A parsed SMT-LIB2 script: the logic, declared symbols, and asserted formulas.
///
/// `decls` and `asserts` are the state after the last command, with `pop`
/// applied. The commands themselves are kept in `events`, and each `check-sat`
/// also records the state in force at that point, so that every query can be
/// answered on its own.
#[derive(Debug, Clone, Default)]
pub struct Script {
    /// The value of `(set-logic ...)`, if the script names one.
    pub logic: Option<String>,
    decls: Vec<Decl>,
    asserts: Vec<Term>,
    events: Vec<Event>,
    checkpoints: Vec<Checkpoint>,
    /// The declaration and assertion counts at each open `push`.
    scopes: Vec<(usize, usize)>,
}

/// A command the solver acts on, in script order.
#[derive(Debug, Clone)]
enum Event {
    Declare(Decl),
    Assert(Term),
    Push,
    Pop,
    /// A `check-sat`, or `check-sat-assuming` with its assumptions.
    Check(Vec<Term>),
}

/// The state at one `check-sat`: the symbols and assertions in force, with the
/// assumptions of that query added as assertions.
#[derive(Debug, Clone)]
struct Checkpoint {
    decls: Vec<Decl>,
    asserts: Vec<Term>,
}

impl Script {
    /// The number of declared symbols.
    pub fn decl_count(&self) -> usize {
        self.decls.len()
    }

    /// The number of asserted formulas.
    pub fn assert_count(&self) -> usize {
        self.asserts.len()
    }

    /// The number of `check-sat` commands in the script.
    pub fn check_count(&self) -> usize {
        self.checkpoints.len()
    }

    /// The script as it stands at its `index`-th `check-sat`: the symbols and
    /// assertions in force there, with that query's assumptions asserted.
    /// Later commands are dropped, as SMT-LIB defines the answer. `None` when
    /// there is no such `check-sat`.
    #[must_use]
    pub fn at_check(&self, index: usize) -> Option<Script> {
        let point = self.checkpoints.get(index)?;
        Some(Script {
            logic: self.logic.clone(),
            decls: point.decls.clone(),
            asserts: point.asserts.clone(),
            ..Script::default()
        })
    }

    /// Lower to a QF_LRA problem: a conjunction of linear `<=` constraints.
    ///
    /// Returns [`SmtError::Unsupported`] if any asserted sub-formula is not a
    /// conjunction of linear comparisons (e.g. it contains a disjunction or a
    /// non-linear term).
    pub fn to_lra(&self) -> Result<LraProblem, SmtError> {
        if self.has_int() {
            // Integer variables need branch and bound, which the LRA path does not
            // do. Treating them as reals would give false answers.
            return Err(SmtError::Unsupported(
                "integer variables need the DPLL(T) lowering (`to_dpllt`)".into(),
            ));
        }
        let mut ctx = LraCtx::default();
        for d in &self.decls {
            if matches!(d.sort, Sort::Real | Sort::Int) {
                ctx.intern(&d.name);
            }
        }
        let combined = self.combined_asserts()?;
        let mut constraints = Vec::new();
        collect_constraints(&combined, &mut ctx, &mut constraints)?;
        // Pad every constraint to a uniform variable count.
        let n = constraints
            .iter()
            .map(|c| c.coeffs.len())
            .max()
            .unwrap_or(0);
        for c in &mut constraints {
            c.coeffs.resize(n, Rational::zero());
        }
        Ok(LraProblem {
            vars: ctx.vars,
            constraints,
        })
    }

    /// Whether a symbol is declared `Int`.
    #[must_use]
    pub fn has_int(&self) -> bool {
        self.decls.iter().any(|d| d.sort == Sort::Int)
    }

    /// Lower to a DPLL(T) problem: any Boolean structure over linear comparisons, with
    /// `div`/`mod` by constants and, when a symbol is `Int`, integer semantics.
    ///
    /// Returns [`SmtError::Unsupported`] for mixed `Int` and `Real` symbols, for
    /// non-integer constants in an integer problem, and for non-constant divisors.
    pub fn to_dpllt(&self) -> Result<ArithProblem, SmtError> {
        let int_mode = self.has_int();
        if int_mode && self.decls.iter().any(|d| d.sort == Sort::Real) {
            return Err(SmtError::Unsupported(
                "Int and Real variables in one script are not supported".into(),
            ));
        }
        let mut ctx = LraCtx {
            allow_int_ops: true,
            ..LraCtx::default()
        };
        let mut arith_syms = HashSet::new();
        for d in &self.decls {
            if matches!(d.sort, Sort::Real | Sort::Int) {
                ctx.intern(&d.name);
                arith_syms.insert(d.name.clone());
            }
        }
        let combined = self.combined_asserts()?;
        let mut enc = Encoder {
            arith: Some(ArithState {
                ctx,
                atoms: Vec::new(),
                arith_syms,
            }),
            ..Encoder::default()
        };
        for d in &self.decls {
            if matches!(d.sort, Sort::Bool) {
                enc.intern_bool(&d.name);
            }
        }
        let root = enc.encode(&combined, true)?;
        enc.add_clause(vec![root]);
        // Side constraints of div/mod hold in every model, so each is a unit clause.
        let side = enc
            .arith
            .as_mut()
            .map(|s| core::mem::take(&mut s.ctx.side))
            .unwrap_or_default();
        for c in side {
            let v = enc.arith_atom(c);
            enc.add_clause(vec![v]);
        }
        let state = enc
            .arith
            .take()
            .ok_or_else(|| SmtError::Unsupported("DPLL(T) state missing".into()))?;
        let n = state.ctx.vars.len();
        let mut atoms = Vec::with_capacity(state.atoms.len());
        for (var, mut c) in state.atoms {
            if int_mode && (!c.rhs.is_integer() || !c.coeffs.iter().all(|x| x.is_integer())) {
                return Err(SmtError::Unsupported(
                    "non-integer constant or coefficient in an integer problem".into(),
                ));
            }
            c.coeffs.resize(n, Rational::zero());
            atoms.push(TheoryAtom { var, constraint: c });
        }
        Ok(ArithProblem {
            vars: state.ctx.vars,
            problem: DptProblem {
                var_count: enc.next_var,
                clauses: enc.clauses,
                atoms,
                n_theory_vars: n,
                int_mode,
            },
        })
    }

    /// Lower to a propositional CNF problem via Tseitin encoding.
    ///
    /// Returns [`SmtError::Unsupported`] if any asserted formula contains an
    /// arithmetic comparison (use [`Script::to_lra`] for those).
    pub fn to_cnf(&self) -> Result<Problem, SmtError> {
        let combined = self.combined_asserts()?;
        // E-graph preprocessing (spec §4.3, §7): simplify the Boolean formula via
        // equality saturation before Tseitin encoding it. This is untrusted
        // preprocessing like the rest of the pipeline; see `egraph` module docs for
        // why that's safe and how it's checked.
        let simplified = crate::egraph::simplify_boolean(&combined)?;
        let mut enc = Encoder::default();
        for d in &self.decls {
            if matches!(d.sort, Sort::Bool) {
                enc.intern_bool(&d.name);
            }
        }
        let root = enc.encode(&simplified, true)?;
        enc.add_clause(vec![root]);
        Ok(Problem {
            var_count: enc.next_var,
            clauses: enc.clauses,
        })
    }

    /// Lower to a QF_BV problem: a conjunction of bit-vector equalities and
    /// unsigned `<` over the fixed-width fragment the core's bit-blaster
    /// supports.
    ///
    /// Returns [`SmtError::Unsupported`] for disjunctions, shifts by
    /// non-constant amounts, widths above 128, or any term outside the
    /// fragment.
    pub fn to_bv(&self) -> Result<BvProblem, SmtError> {
        let mut ctx = BvCtx::default();
        for d in &self.decls {
            if let Sort::BitVec(w) = d.sort {
                if w == 0 || w > 128 {
                    return Err(SmtError::Unsupported(format!(
                        "bit-vector width {} out of the supported 1..=128",
                        w
                    )));
                }
                ctx.intern(&d.name, w as u8);
            }
        }
        let combined = self.combined_asserts()?;
        let mut assertions = Vec::new();
        collect_bv_assertions(&combined, &mut ctx, &mut assertions)?;
        Ok(BvProblem {
            var_count: ctx.names.len() as u32,
            names: ctx.names.clone(),
            assertions,
        })
    }

    /// Lower the script's commands to bit-vector steps, in order, for an
    /// incremental solver. Every declared bit-vector symbol gets one id, so the
    /// ids do not change when a scope is popped.
    ///
    /// # Errors
    ///
    /// Returns [`SmtError::Unsupported`] for a bit-vector width outside
    /// `1..=128`, for a symbol redeclared at another width, and for any formula
    /// outside the QF_BV subset.
    pub fn to_bv_incremental(&self) -> Result<BvScript, SmtError> {
        let mut ctx = BvCtx::default();
        let mut steps = Vec::new();
        for event in &self.events {
            match event {
                Event::Declare(decl) => {
                    if let Sort::BitVec(w) = decl.sort {
                        if w == 0 || w > 128 {
                            return Err(SmtError::Unsupported(format!(
                                "bit-vector width {} out of the supported 1..=128",
                                w
                            )));
                        }
                        if ctx
                            .lookup(&decl.name)
                            .is_some_and(|(_, known)| known != w as u8)
                        {
                            return Err(SmtError::Unsupported(format!(
                                "{:?} redeclared at another width",
                                decl.name
                            )));
                        }
                        ctx.intern(&decl.name, w as u8);
                    }
                }
                Event::Assert(term) => steps.push(BvStep::Assert(bv_formula(term, &mut ctx)?)),
                Event::Push => steps.push(BvStep::Push),
                Event::Pop => steps.push(BvStep::Pop),
                Event::Check(assumptions) => {
                    let formulas = assumptions
                        .iter()
                        .map(|t| bv_formula(t, &mut ctx))
                        .collect::<Result<Vec<_>, _>>()?;
                    steps.push(BvStep::Check(formulas));
                }
            }
        }
        Ok(BvScript {
            var_count: ctx.names.len() as u32,
            names: ctx.names,
            steps,
        })
    }

    /// Lower to a QF_AX problem: a conjunction of ground equalities between
    /// element terms (`var`/const/`select`) and array terms
    /// (`avar`/`store`/constant arrays).
    ///
    /// The element universe is non-negative 64-bit integers regardless of the
    /// declared index/value sorts — a documented limitation of this subset.
    pub fn to_array(&self) -> Result<ArrayProblem, SmtError> {
        let mut ctx = AxParserCtx::default();
        // Element variables first (dense ids in declaration order), then
        // array variables.
        for d in &self.decls {
            if matches!(d.sort, Sort::Int | Sort::Real) {
                ctx.intern_elem(&d.name);
            }
        }
        for d in &self.decls {
            if matches!(d.sort, Sort::Array) {
                ctx.intern_arr(&d.name);
            }
        }
        let combined = self.combined_asserts()?;
        let mut assertions = Vec::new();
        collect_ax_assertions(&combined, &mut ctx, &mut assertions)?;
        Ok(ArrayProblem {
            avar_count: ctx.avars.len() as u32,
            evar_count: ctx.evars.len() as u32,
            avars: ctx.avars,
            evars: ctx.evars,
            assertions,
        })
    }

    /// Combine all asserted formulas into a single `and`.
    fn combined_asserts(&self) -> Result<Term, SmtError> {
        if self.asserts.is_empty() {
            return Err(SmtError::NoAsserts);
        }
        Ok(Term::App(Op::And, self.asserts.to_vec()))
    }
}

/// A DPLL(T) problem from SMT-LIB2, with the names of its theory variables.
#[derive(Debug, Clone)]
pub struct ArithProblem {
    /// Theory variable names, in column order. Names beginning with `!` are auxiliary
    /// variables from `div`/`mod` lowering, not user symbols.
    pub vars: Vec<String>,
    /// The problem for the lazy DPLL(T) loop.
    pub problem: DptProblem,
}

/// A linear-arithmetic problem in `<=` form, ready for the core's FM/Simplex engine.
#[derive(Debug, Clone)]
pub struct LraProblem {
    /// Variable names, in column order.
    pub vars: Vec<String>,
    /// Constraints `Σ coeffs[i]·x_i <= rhs`.
    pub constraints: Vec<LinConstraint>,
}

impl LraProblem {
    /// The number of variables.
    pub fn var_count(&self) -> usize {
        self.vars.len()
    }
}

// ---------------------------------------------------------------------------
// LRA lowering
// ---------------------------------------------------------------------------

#[derive(Default)]
struct LraCtx {
    vars: Vec<String>,
    idx: HashMap<String, usize>,
    /// Hard constraints that `div`/`mod` lowering introduces. They define auxiliary
    /// variables, so they hold in every model and are asserted unconditionally.
    side: Vec<LinConstraint>,
    /// Set only by the integer (DPLL(T)) lowering, which can carry `side`.
    allow_int_ops: bool,
    /// Counter for fresh auxiliary variable names.
    aux: usize,
}

impl LraCtx {
    fn intern(&mut self, name: &str) -> usize {
        if let Some(&i) = self.idx.get(name) {
            return i;
        }
        let i = self.vars.len();
        self.vars.push(name.to_string());
        self.idx.insert(name.to_string(), i);
        i
    }

    /// A fresh auxiliary name. It starts with `!`, which no SMT-LIB symbol can, so it
    /// never clashes with a declared name.
    fn fresh_aux(&mut self, tag: &str) -> String {
        self.aux += 1;
        format!("!{tag}{}", self.aux)
    }
}

/// A linear expression: coefficients per variable plus a constant term.
struct Linear {
    coeffs: Vec<Rational>,
    constant: Rational,
}

fn collect_constraints(
    term: &Term,
    ctx: &mut LraCtx,
    out: &mut Vec<LinConstraint>,
) -> Result<(), SmtError> {
    match term {
        Term::App(Op::And, args) => {
            for a in args {
                collect_constraints(a, ctx, out)?;
            }
            Ok(())
        }
        Term::App(Op::Not, args) => {
            if args.len() != 1 {
                return Err(SmtError::BadArity("not expects 1 argument".into()));
            }
            negate_comparison(&args[0], ctx, out)
        }
        Term::App(Op::Le, args) => mk_cmp(args, ctx, out, CmpDir::Le, false),
        Term::App(Op::Lt, args) => mk_cmp(args, ctx, out, CmpDir::Le, true),
        Term::App(Op::Ge, args) => mk_cmp(args, ctx, out, CmpDir::Ge, false),
        Term::App(Op::Gt, args) => mk_cmp(args, ctx, out, CmpDir::Ge, true),
        Term::App(Op::Eq, args) => {
            // a = b  =>  a <= b  and  b <= a
            mk_cmp(args, ctx, out, CmpDir::Le, false)?;
            mk_cmp(args, ctx, out, CmpDir::Ge, false)
        }
        _ => Err(SmtError::Unsupported(
            "LRA lowering supports only conjunctions of linear comparisons".into(),
        )),
    }
}

enum CmpDir {
    Le,
    Ge,
}

/// Lowers `args[0] R args[1]` where `R` is `<=` (`CmpDir::Le`) or `>=` (`CmpDir::Ge`),
/// strict when `strict` is set.
fn mk_cmp(
    args: &[Term],
    ctx: &mut LraCtx,
    out: &mut Vec<LinConstraint>,
    dir: CmpDir,
    strict: bool,
) -> Result<(), SmtError> {
    if args.len() != 2 {
        return Err(SmtError::BadArity("comparison expects 2 arguments".into()));
    }
    let p = linear(&args[0], ctx)?;
    let q = linear(&args[1], ctx)?;
    let n = p.coeffs.len().max(q.coeffs.len());
    let mut pc = p.coeffs;
    let mut qc = q.coeffs;
    pc.resize(n, Rational::zero());
    qc.resize(n, Rational::zero());
    let coeffs = match dir {
        CmpDir::Le => sub_vec(&pc, &qc)?,
        CmpDir::Ge => sub_vec(&qc, &pc)?,
    };
    let rhs = match dir {
        CmpDir::Le => q
            .constant
            .add(p.constant.neg())
            .ok_or_else(|| SmtError::BadNumber("arithmetic overflow".into()))?,
        CmpDir::Ge => p
            .constant
            .add(q.constant.neg())
            .ok_or_else(|| SmtError::BadNumber("arithmetic overflow".into()))?,
    };
    out.push(LinConstraint {
        coeffs,
        rhs,
        strict,
    });
    Ok(())
}

fn negate_comparison(
    term: &Term,
    ctx: &mut LraCtx,
    out: &mut Vec<LinConstraint>,
) -> Result<(), SmtError> {
    // Exact negations of the comparisons:
    //   not(a <= b) = a > b   =>  b < a   (strict)
    //   not(a <  b) = a >= b  =>  b <= a
    //   not(a >= b) = a < b   =>  a < b   (strict)
    //   not(a >  b) = a <= b  =>  a <= b
    match term {
        Term::App(Op::Le, a) => mk_cmp(a, ctx, out, CmpDir::Ge, true),
        Term::App(Op::Lt, a) => mk_cmp(a, ctx, out, CmpDir::Ge, false),
        Term::App(Op::Ge, a) => mk_cmp(a, ctx, out, CmpDir::Le, true),
        Term::App(Op::Gt, a) => mk_cmp(a, ctx, out, CmpDir::Le, false),
        Term::App(Op::Eq, a) => {
            // not(a = b): a < b or a > b  =>  a disjunction, unsupported in pure LRA.
            let _ = a;
            Err(SmtError::Unsupported(
                "negated equality is a disjunction; not supported by the LRA subset".into(),
            ))
        }
        _ => Err(SmtError::Unsupported(
            "negation of a non-comparison is not supported by the LRA subset".into(),
        )),
    }
}

fn linear(term: &Term, ctx: &mut LraCtx) -> Result<Linear, SmtError> {
    match term {
        Term::Num(r) => Ok(Linear {
            coeffs: Vec::new(),
            constant: *r,
        }),
        Term::Sym(name) => {
            let i = ctx.intern(name);
            let mut coeffs = vec![Rational::zero(); i + 1];
            coeffs[i] = Rational::from_i64(1);
            Ok(Linear {
                coeffs,
                constant: Rational::zero(),
            })
        }
        Term::App(Op::Add, args) => {
            let mut coeffs = Vec::new();
            let mut constant = Rational::zero();
            for a in args {
                let l = linear(a, ctx)?;
                let n = coeffs.len().max(l.coeffs.len());
                coeffs.resize(n, Rational::zero());
                for (i, c) in l.coeffs.iter().enumerate() {
                    coeffs[i] = coeffs[i]
                        .add(*c)
                        .ok_or_else(|| SmtError::BadNumber("arithmetic overflow".into()))?;
                }
                constant = constant
                    .add(l.constant)
                    .ok_or_else(|| SmtError::BadNumber("arithmetic overflow".into()))?;
            }
            Ok(Linear { coeffs, constant })
        }
        Term::App(Op::Sub, args) => {
            if args.is_empty() {
                return Err(SmtError::BadArity("'-' needs >=1 argument".into()));
            }
            let mut acc = linear(&args[0], ctx)?;
            if args.len() == 1 {
                // unary minus
                for c in acc.coeffs.iter_mut() {
                    *c = c.neg();
                }
                acc.constant = acc.constant.neg();
                return Ok(acc);
            }
            for a in &args[1..] {
                let l = linear(a, ctx)?;
                let n = acc.coeffs.len().max(l.coeffs.len());
                acc.coeffs.resize(n, Rational::zero());
                for (i, c) in l.coeffs.iter().enumerate() {
                    acc.coeffs[i] = acc.coeffs[i]
                        .add(c.neg())
                        .ok_or_else(|| SmtError::BadNumber("arithmetic overflow".into()))?;
                }
                acc.constant = acc
                    .constant
                    .add(l.constant.neg())
                    .ok_or_else(|| SmtError::BadNumber("arithmetic overflow".into()))?;
            }
            Ok(acc)
        }
        Term::App(Op::Mul, args) => {
            if args.len() != 2 {
                return Err(SmtError::BadArity("'*' expects 2 arguments".into()));
            }
            let scaled = match (const_value(&args[0]), const_value(&args[1])) {
                (Some(k), _) => Some((k, &args[1])),
                (None, Some(k)) => Some((k, &args[0])),
                (None, None) => None,
            };
            match scaled {
                Some((k, other)) => {
                    let r = &k;
                    let l = linear(other, ctx)?;
                    let coeffs = l
                        .coeffs
                        .iter()
                        .map(|c| c.mul(*r))
                        .collect::<Option<Vec<_>>>()
                        .ok_or_else(|| SmtError::BadNumber("multiplication overflow".into()))?;
                    let constant = l
                        .constant
                        .mul(*r)
                        .ok_or_else(|| SmtError::BadNumber("multiplication overflow".into()))?;
                    Ok(Linear { coeffs, constant })
                }
                None => Err(SmtError::Unsupported(
                    "non-linear multiplication is not supported".into(),
                )),
            }
        }
        Term::App(op @ (Op::IntDiv | Op::Mod), args) => {
            if !ctx.allow_int_ops {
                return Err(SmtError::Unsupported(
                    "div and mod need the integer (DPLL(T)) path".into(),
                ));
            }
            if args.len() != 2 {
                return Err(SmtError::BadArity("div and mod expect 2 arguments".into()));
            }
            let divisor = match const_value(&args[1]) {
                Some(r) if r.is_integer() && !r.is_zero() => r
                    .num()
                    .ok_or_else(|| SmtError::BadNumber("arithmetic overflow".into()))?,
                Some(_) => {
                    return Err(SmtError::BadNumber(
                        "div or mod by zero or by a non-integer".into(),
                    ))
                }
                None => {
                    return Err(SmtError::Unsupported(
                        "div and mod by a non-constant are not supported".into(),
                    ))
                }
            };
            let t = linear(&args[0], ctx)?;
            let q_name = ctx.fresh_aux("div");
            let r_name = ctx.fresh_aux("mod");
            let q = ctx.intern(&q_name);
            let r = ctx.intern(&r_name);
            let n = ctx.vars.len();
            let ovf = || SmtError::BadNumber("arithmetic overflow".into());
            let mut lhs = t.coeffs.clone();
            lhs.resize(n, Rational::zero());
            // t = c*q + r, written as E <= -t.constant and -E <= t.constant, where
            // E = t.coeffs - c*e_q - e_r.
            let cq = Rational::new(divisor, 1).ok_or_else(ovf)?;
            lhs[q] = lhs[q].add(cq.neg()).ok_or_else(ovf)?;
            lhs[r] = lhs[r].add(Rational::from_i64(-1)).ok_or_else(ovf)?;
            let neg_lhs: Vec<Rational> = lhs.iter().map(|c| c.neg()).collect();
            ctx.side.push(LinConstraint::le(lhs, t.constant.neg()));
            ctx.side.push(LinConstraint::le(neg_lhs, t.constant));
            // 0 <= r, and r <= |c| - 1.
            let mut nonneg_r = vec![Rational::zero(); n];
            nonneg_r[r] = Rational::from_i64(-1);
            ctx.side.push(LinConstraint::le(nonneg_r, Rational::zero()));
            let bound = divisor.checked_abs().ok_or_else(ovf)? - 1;
            let mut below_r = vec![Rational::zero(); n];
            below_r[r] = Rational::from_i64(1);
            ctx.side.push(LinConstraint::le(
                below_r,
                Rational::new(bound, 1).ok_or_else(ovf)?,
            ));
            let idx = if matches!(op, Op::IntDiv) { q } else { r };
            let mut coeffs = vec![Rational::zero(); n];
            coeffs[idx] = Rational::from_i64(1);
            Ok(Linear {
                coeffs,
                constant: Rational::zero(),
            })
        }
        Term::App(Op::Div, args) => {
            if args.len() != 2 {
                return Err(SmtError::BadArity("'/' expects 2 arguments".into()));
            }
            let denom = match const_value(&args[1]) {
                Some(r) if !r.is_zero() => r,
                Some(_) => return Err(SmtError::BadNumber("division by zero".into())),
                _ => {
                    return Err(SmtError::Unsupported(
                        "division by a non-constant is not supported".into(),
                    ))
                }
            };
            let inv = Rational::from_i64(1)
                .checked_div(denom)
                .ok_or_else(|| SmtError::BadNumber("division overflow".into()))?;
            let l = linear(&args[0], ctx)?;
            let coeffs = l
                .coeffs
                .iter()
                .map(|c| c.mul(inv))
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| SmtError::BadNumber("division overflow".into()))?;
            let constant = l
                .constant
                .mul(inv)
                .ok_or_else(|| SmtError::BadNumber("division overflow".into()))?;
            Ok(Linear { coeffs, constant })
        }
        _ => Err(SmtError::Unsupported(
            "term is not a linear arithmetic expression".into(),
        )),
    }
}

/// The value of a constant arithmetic term: a numeral, or `-`, `+` and `*` over
/// constants. `None` if the term mentions a variable or overflows.
fn const_value(term: &Term) -> Option<Rational> {
    match term {
        Term::Num(r) => Some(*r),
        Term::App(Op::Sub, args) => {
            let (first, rest) = args.split_first()?;
            let first = const_value(first)?;
            if rest.is_empty() {
                return Some(first.neg());
            }
            rest.iter()
                .try_fold(first, |acc, a| acc.add(const_value(a)?.neg()))
        }
        Term::App(Op::Add, args) => args
            .iter()
            .try_fold(Rational::zero(), |acc, a| acc.add(const_value(a)?)),
        Term::App(Op::Mul, args) => args
            .iter()
            .try_fold(Rational::from_i64(1), |acc, a| acc.mul(const_value(a)?)),
        _ => None,
    }
}

fn sub_vec(a: &[Rational], b: &[Rational]) -> Result<Vec<Rational>, SmtError> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let x = a.get(i).copied().unwrap_or_else(Rational::zero);
        let y = b.get(i).copied().unwrap_or_else(Rational::zero);
        out.push(
            x.add(y.neg())
                .ok_or_else(|| SmtError::BadNumber("arithmetic overflow".into()))?,
        );
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// SAT (Tseitin) lowering
// ---------------------------------------------------------------------------

#[derive(Default)]
struct Encoder {
    clauses: Vec<Vec<i32>>,
    next_var: u32,
    bool_vars: HashMap<String, i32>,
    /// Present only for the DPLL(T) lowering: arithmetic comparisons become atoms.
    arith: Option<ArithState>,
}

/// State of the DPLL(T) lowering that the Tseitin encoder shares.
#[derive(Default)]
struct ArithState {
    ctx: LraCtx,
    /// Each atom: its SAT variable, and its constraint as a positive literal.
    atoms: Vec<(i32, LinConstraint)>,
    /// Names of the Int and Real symbols, to tell arithmetic equalities from `Bool` ones.
    arith_syms: HashSet<String>,
}

/// Whether two constraints are equal, treating missing trailing coefficients as zero.
fn same_constraint(a: &LinConstraint, b: &LinConstraint) -> bool {
    if a.strict != b.strict || a.rhs != b.rhs {
        return false;
    }
    let n = a.coeffs.len().max(b.coeffs.len());
    (0..n).all(|i| {
        a.coeffs.get(i).copied().unwrap_or_else(Rational::zero)
            == b.coeffs.get(i).copied().unwrap_or_else(Rational::zero)
    })
}

impl Encoder {
    /// Whether a term denotes an arithmetic value, so that `=` between two of them is
    /// an arithmetic equality and not a Boolean one.
    fn is_arith_term(&self, term: &Term) -> bool {
        match term {
            Term::Num(_) => true,
            Term::Sym(name) => self
                .arith
                .as_ref()
                .is_some_and(|a| a.arith_syms.contains(name)),
            Term::App(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::IntDiv | Op::Mod, _) => true,
            _ => false,
        }
    }

    /// The SAT variable for an arithmetic atom, shared by equal constraints.
    fn arith_atom(&mut self, c: LinConstraint) -> i32 {
        if let Some(state) = &self.arith {
            if let Some((v, _)) = state.atoms.iter().find(|(_, a)| same_constraint(a, &c)) {
                return *v;
            }
        }
        let v = self.fresh();
        if let Some(state) = self.arith.as_mut() {
            state.atoms.push((v, c));
        }
        v
    }

    /// Encodes `args[0] op args[1]` as an atom, true under `polarity` exactly when the
    /// comparison holds.
    fn encode_cmp(&mut self, op: Op, args: &[Term], polarity: bool) -> Result<i32, SmtError> {
        let (dir, strict) = match op {
            Op::Le => (CmpDir::Le, false),
            Op::Lt => (CmpDir::Le, true),
            Op::Ge => (CmpDir::Ge, false),
            _ => (CmpDir::Ge, true),
        };
        let mut out = Vec::new();
        let state = self.arith.as_mut().ok_or_else(|| {
            SmtError::Unsupported("arithmetic comparison outside the DPLL(T) lowering".into())
        })?;
        mk_cmp(args, &mut state.ctx, &mut out, dir, strict)?;
        let c = out
            .pop()
            .ok_or_else(|| SmtError::BadArity("comparison produced no constraint".into()))?;
        let v = self.arith_atom(c);
        Ok(if polarity { v } else { -v })
    }

    fn intern_bool(&mut self, name: &str) -> i32 {
        if let Some(&v) = self.bool_vars.get(name) {
            return v;
        }
        self.next_var += 1;
        let v = self.next_var as i32;
        self.bool_vars.insert(name.to_string(), v);
        v
    }

    fn fresh(&mut self) -> i32 {
        self.next_var += 1;
        self.next_var as i32
    }

    fn add_clause(&mut self, c: Vec<i32>) {
        self.clauses.push(c);
    }

    /// Encode `term` and return a literal `l` that is true iff `term` is true under
    /// the given `polarity` (the caller asserts the root as true).
    fn encode(&mut self, term: &Term, polarity: bool) -> Result<i32, SmtError> {
        // Convention: the returned literal `l` is *true* iff `term` has the truth value
        // `polarity` (so `l` true <=> term is true, when `polarity` is true).
        let l = match term {
            Term::App(op @ (Op::Le | Op::Lt | Op::Ge | Op::Gt), args) if self.arith.is_some() => {
                self.encode_cmp(*op, args, polarity)?
            }
            Term::App(Op::Eq, args)
                if self.arith.is_some() && args.len() == 2 && self.is_arith_term(&args[0]) =>
            {
                // a = b  is  a <= b and b <= a
                let both = Term::App(
                    Op::And,
                    vec![
                        Term::App(Op::Le, vec![args[0].clone(), args[1].clone()]),
                        Term::App(Op::Le, vec![args[1].clone(), args[0].clone()]),
                    ],
                );
                self.encode(&both, polarity)?
            }
            Term::Bool(b) => {
                let v = self.fresh();
                self.add_clause(vec![if *b { v } else { -v }]);
                if polarity {
                    v
                } else {
                    -v
                }
            }
            Term::Sym(name) => {
                let v = self.intern_bool(name);
                if polarity {
                    v
                } else {
                    -v
                }
            }
            Term::Num(_) => {
                return Err(SmtError::Unsupported(
                    "numeric constant in boolean position".into(),
                ))
            }
            Term::App(Op::Not, args) => {
                if args.len() != 1 {
                    return Err(SmtError::BadArity("not expects 1 argument".into()));
                }
                self.encode(&args[0], !polarity)?
            }
            Term::App(Op::And, args) => {
                let mut lits = Vec::with_capacity(args.len());
                for a in args {
                    lits.push(self.encode(a, true)?);
                }
                let v = self.fresh();
                for &li in &lits {
                    self.add_clause(vec![-v, li]);
                }
                let mut big = vec![v];
                for &li in &lits {
                    big.push(-li);
                }
                self.add_clause(big);
                if polarity {
                    v
                } else {
                    -v
                }
            }
            Term::App(Op::Or, args) => {
                let mut lits = Vec::with_capacity(args.len());
                for a in args {
                    lits.push(self.encode(a, true)?);
                }
                let v = self.fresh();
                for &li in &lits {
                    self.add_clause(vec![v, -li]);
                }
                let mut big = vec![-v];
                for &li in &lits {
                    big.push(li);
                }
                self.add_clause(big);
                if polarity {
                    v
                } else {
                    -v
                }
            }
            Term::App(Op::Imp, args) => {
                if args.len() != 2 {
                    return Err(SmtError::BadArity("=> expects 2 arguments".into()));
                }
                // a => b  ==  (not a) or b
                let not_a = Term::App(Op::Not, vec![args[0].clone()]);
                let or_term = Term::App(Op::Or, vec![not_a, args[1].clone()]);
                self.encode(&or_term, polarity)?
            }
            Term::App(Op::Xor, args) => {
                if args.len() != 2 {
                    return Err(SmtError::BadArity("xor expects 2 arguments".into()));
                }
                let a = self.encode(&args[0], true)?;
                let b = self.encode(&args[1], true)?;
                let v = self.fresh();
                self.add_clause(vec![-v, a, b]);
                self.add_clause(vec![-v, -a, -b]);
                self.add_clause(vec![v, -a, b]);
                self.add_clause(vec![v, a, -b]);
                if polarity {
                    v
                } else {
                    -v
                }
            }
            Term::App(Op::Ite, args) => {
                if args.len() != 3 {
                    return Err(SmtError::BadArity("ite expects 3 arguments".into()));
                }
                // ite(c, a, b) == (c and a) or (not c and b)
                let branch1 = Term::App(Op::And, vec![args[0].clone(), args[1].clone()]);
                let not_c = Term::App(Op::Not, vec![args[0].clone()]);
                let branch2 = Term::App(Op::And, vec![not_c, args[2].clone()]);
                let or_term = Term::App(Op::Or, vec![branch1, branch2]);
                self.encode(&or_term, polarity)?
            }
            Term::App(Op::Eq, args) => {
                if args.len() != 2 {
                    return Err(SmtError::BadArity("= expects 2 arguments".into()));
                }
                let a = self.encode(&args[0], true)?;
                let b = self.encode(&args[1], true)?;
                let v = self.fresh();
                self.add_clause(vec![-v, a, -b]);
                self.add_clause(vec![-v, -a, b]);
                self.add_clause(vec![v, a, b]);
                self.add_clause(vec![v, -a, -b]);
                if polarity {
                    v
                } else {
                    -v
                }
            }
            Term::App(Op::Distinct, args) => {
                // Boolean distinct of two terms is exactly XOR.
                if args.len() != 2 {
                    return Err(SmtError::Unsupported(
                        "distinct is only supported on 2 boolean terms".into(),
                    ));
                }
                let a = self.encode(&args[0], true)?;
                let b = self.encode(&args[1], true)?;
                let v = self.fresh();
                self.add_clause(vec![-v, a, b]);
                self.add_clause(vec![-v, -a, -b]);
                self.add_clause(vec![v, -a, b]);
                self.add_clause(vec![v, a, -b]);
                if polarity {
                    v
                } else {
                    -v
                }
            }
            Term::App(Op::Le, _)
            | Term::App(Op::Lt, _)
            | Term::App(Op::Ge, _)
            | Term::App(Op::Gt, _) => {
                return Err(SmtError::Unsupported(
                    "arithmetic comparison in a boolean formula; use the LRA path".into(),
                ))
            }
            Term::App(Op::Other, _)
            | Term::App(Op::Add, _)
            | Term::App(Op::Sub, _)
            | Term::App(Op::Mul, _)
            | Term::App(Op::Div | Op::IntDiv | Op::Mod, _)
            | Term::App(
                Op::BvNot
                | Op::BvNeg
                | Op::BvAnd
                | Op::BvOr
                | Op::BvXor
                | Op::BvAdd
                | Op::BvSub
                | Op::BvMul
                | Op::BvShl
                | Op::BvLShr
                | Op::BvUlt
                | Op::BvUle
                | Op::BvSle
                | Op::BvSlt
                | Op::BvUdiv
                | Op::BvUrem
                | Op::BvSdiv
                | Op::BvSrem
                | Op::BvSmod
                | Op::Concat
                | Op::Select
                | Op::Store,
                _,
            ) => {
                return Err(SmtError::Unsupported(
                    "non-boolean term in a boolean formula".into(),
                ))
            }
            Term::BvLit(_, _) | Term::Extract(_, _) | Term::ConstArray(_) | Term::Indexed(_, _) => {
                return Err(SmtError::Unsupported(
                    "theory constant in a boolean formula".into(),
                ))
            }
        };
        Ok(l)
    }
}

// ---------------------------------------------------------------------------
// Top-level parse
// ---------------------------------------------------------------------------

/// Parse an SMT-LIB2 script string into a [`Script`].
/// Parse a script, reporting the line of the command that failed.
///
/// Structural errors, such as unbalanced parentheses, belong to no single command
/// and report line `0`.
pub fn parse_script_located(input: &str) -> Result<Script, Located<SmtError>> {
    let (toks, lines) = tokenize(input)?;
    let mut pos = 0;
    let sexps = parse_sexps(&toks, &mut pos, 0).map_err(whole_document)?;
    if pos != toks.len() {
        return Err(whole_document(SmtError::Parse("unexpected ')'".into())));
    }

    let starts = top_level_starts(&toks);
    let mut script = Script::default();
    for (k, sexp) in sexps.iter().enumerate() {
        apply_command(&mut script, sexp).map_err(|error| Located {
            // The command is located at its opening parenthesis.
            line: starts.get(k).and_then(|&t| lines.get(t)).map_or(0, |p| p.0),
            column: starts.get(k).and_then(|&t| lines.get(t)).map_or(0, |p| p.1),
            error,
        })?;
    }
    Ok(script)
}

/// Parse a script. [`parse_script_located`] also reports where an error was found.
pub fn parse_script(input: &str) -> Result<Script, SmtError> {
    parse_script_located(input).map_err(|e| e.error)
}

fn whole_document(error: SmtError) -> Located<SmtError> {
    Located {
        line: 0,
        column: 0,
        error,
    }
}

/// The token index at which each top-level item of `toks` starts, in order.
fn top_level_starts(toks: &[Tok]) -> Vec<usize> {
    let mut starts = Vec::new();
    let mut depth = 0usize;
    for (i, tok) in toks.iter().enumerate() {
        match tok {
            Tok::LParen => {
                if depth == 0 {
                    starts.push(i);
                }
                depth += 1;
            }
            Tok::RParen => depth = depth.saturating_sub(1),
            Tok::Atom(_) => {
                if depth == 0 {
                    starts.push(i);
                }
            }
        }
    }
    starts
}

/// Apply one top-level command to `script`. Commands with no effect on the problem
/// (`set-option`, `check-sat`, `get-model`, `exit`) are accepted and ignored.
fn apply_command(script: &mut Script, sexp: &Sexp) -> Result<(), SmtError> {
    let Sexp::List(items) = sexp else {
        return Ok(());
    };
    let Some(Sexp::Atom(head)) = items.first() else {
        return Ok(());
    };
    match head.as_str() {
        "set-logic" => {
            if let Some(Sexp::Atom(l)) = items.get(1) {
                script.logic = Some(l.clone());
            }
        }
        "declare-fun" | "declare-const" => match parse_decl(head, items) {
            Some(decl) => {
                if script.decls.len() >= MAX_DECLARATIONS {
                    return Err(SmtError::Unsupported(format!(
                        "more than {MAX_DECLARATIONS} declared symbols"
                    )));
                }
                script.events.push(Event::Declare(decl.clone()));
                script.decls.push(decl);
            }
            None => return Err(SmtError::Parse(format!("malformed {}", head))),
        },
        "push" => {
            let count = scope_count(items)?;
            if count > MAX_SCOPE_PUSH {
                return Err(SmtError::Unsupported(format!(
                    "push {count}: more than {MAX_SCOPE_PUSH} scopes in one command"
                )));
            }
            for _ in 0..count {
                script
                    .scopes
                    .push((script.decls.len(), script.asserts.len()));
                script.events.push(Event::Push);
            }
        }
        "pop" => {
            let count = scope_count(items)?;
            if count > script.scopes.len() {
                return Err(SmtError::Parse(format!(
                    "pop {count} with only {} open scope(s)",
                    script.scopes.len()
                )));
            }
            for _ in 0..count {
                if let Some((decls, asserts)) = script.scopes.pop() {
                    script.decls.truncate(decls);
                    script.asserts.truncate(asserts);
                }
                script.events.push(Event::Pop);
            }
        }
        "check-sat" => record_check(script, Vec::new()),
        "check-sat-assuming" => {
            let Some(Sexp::List(list)) = items.get(1) else {
                return Err(SmtError::Parse("check-sat-assuming expects a list".into()));
            };
            let assumptions = list
                .iter()
                .map(sexp_to_term)
                .collect::<Result<Vec<_>, _>>()?;
            record_check(script, assumptions);
        }
        "define-fun" | "define-sort" | "declare-sort" | "reset" | "reset-assertions"
        | "get-value" => {
            return Err(SmtError::Unsupported(format!("command `{}`", head)));
        }
        "assert" => match items.get(1) {
            Some(body) => {
                let term = sexp_to_term(body)?;
                script.events.push(Event::Assert(term.clone()));
                script.asserts.push(term);
            }
            None => return Err(SmtError::Parse("assert without a formula".into())),
        },
        _ => {}
    }
    Ok(())
}

/// The count argument of `push` or `pop`: `(push)` opens one scope.
fn scope_count(items: &[Sexp]) -> Result<usize, SmtError> {
    match items.get(1) {
        None => Ok(1),
        Some(Sexp::Atom(a)) => a
            .parse::<usize>()
            .map_err(|_| SmtError::Parse(format!("bad scope count {a:?}"))),
        Some(_) => Err(SmtError::Parse("scope count must be a numeral".into())),
    }
}

/// Records a `check-sat` with its assumptions: the state in force, and the
/// event for the bit-vector driver.
fn record_check(script: &mut Script, assumptions: Vec<Term>) {
    let mut asserts = script.asserts.clone();
    asserts.extend(assumptions.iter().cloned());
    script.checkpoints.push(Checkpoint {
        decls: script.decls.clone(),
        asserts,
    });
    script.events.push(Event::Check(assumptions));
}

fn parse_decl(head: &str, items: &[Sexp]) -> Option<Decl> {
    let name = match items.get(1) {
        Some(Sexp::Atom(n)) => n.clone(),
        _ => return None,
    };
    // declare-const: (declare-const x Real)
    // declare-fun:    (declare-fun x () Real)
    let sort_sexp = if head == "declare-const" {
        items.get(2)
    } else {
        items.get(3)
    }?;
    let sort = parse_sort(sort_sexp)?;
    Some(Decl { name, sort })
}

// ---------------------------------------------------------------------------
// Bit-vector lowering (QF_BV subset)
// ---------------------------------------------------------------------------

/// A lowered QF_BV problem, ready for the core's bit-blasting engine.
#[derive(Debug, Clone)]
pub struct BvProblem {
    /// Number of bit-vector variables; ids are dense in `0..var_count`.
    pub var_count: u32,
    /// Variable names by id (for model display).
    pub names: Vec<String>,
    /// The conjunction of asserted comparisons.
    pub assertions: Vec<BvAssertion>,
}

#[derive(Default)]
struct BvCtx {
    names: Vec<String>,
    idx: HashMap<String, (u32, u8)>,
}

impl BvCtx {
    fn intern(&mut self, name: &str, width: u8) {
        if !self.idx.contains_key(name) {
            let id = self.names.len() as u32;
            self.names.push(name.to_string());
            self.idx.insert(name.to_string(), (id, width));
        }
    }

    fn lookup(&self, name: &str) -> Option<(u32, u8)> {
        self.idx.get(name).copied()
    }
}

/// One step of an incremental bit-vector script.
#[derive(Clone, Debug)]
pub enum BvStep {
    /// Open a scope.
    Push,
    /// Close the innermost scope, retracting its assertions.
    Pop,
    /// Assert a formula in the current scope.
    Assert(BvFormula),
    /// Check the formulas in force, with these assumptions.
    Check(Vec<BvFormula>),
}

/// A script lowered for the incremental bit-vector solver.
#[derive(Clone, Debug)]
pub struct BvScript {
    /// Number of bit-vector variables; ids are dense in `0..var_count`.
    pub var_count: u32,
    /// Variable names by id, for model display.
    pub names: Vec<String>,
    /// The commands, in order.
    pub steps: Vec<BvStep>,
}

/// Lowers a Boolean term over bit-vectors to a formula. Conjunction, disjunction
/// and negation are kept; comparisons are the atoms of [`collect_bv_assertions`].
fn bv_formula(term: &Term, ctx: &mut BvCtx) -> Result<BvFormula, SmtError> {
    match term {
        Term::Bool(b) => Ok(BvFormula::Const(*b)),
        Term::App(Op::And, args) => Ok(BvFormula::And(
            args.iter()
                .map(|a| bv_formula(a, ctx))
                .collect::<Result<_, _>>()?,
        )),
        Term::App(Op::Or, args) => Ok(BvFormula::Or(
            args.iter()
                .map(|a| bv_formula(a, ctx))
                .collect::<Result<_, _>>()?,
        )),
        Term::App(Op::Not, args) => match args.as_slice() {
            [inner] => Ok(BvFormula::Not(Box::new(bv_formula(inner, ctx)?))),
            _ => Err(SmtError::BadArity("not expects 1 argument".into())),
        },
        _ => {
            let mut atoms = Vec::new();
            collect_bv_assertions(term, ctx, &mut atoms)?;
            Ok(BvFormula::And(
                atoms.into_iter().map(BvFormula::Atom).collect(),
            ))
        }
    }
}

fn collect_bv_assertions(
    term: &Term,
    ctx: &mut BvCtx,
    out: &mut Vec<BvAssertion>,
) -> Result<(), SmtError> {
    match term {
        Term::App(Op::And, args) => {
            for a in args {
                collect_bv_assertions(a, ctx, out)?;
            }
            Ok(())
        }
        Term::Bool(true) => Ok(()),
        Term::App(Op::Eq, args) => {
            if args.len() != 2 {
                return Err(SmtError::BadArity("equality expects 2 arguments".into()));
            }
            let l = bv_term(&args[0], ctx)?;
            let r = bv_term(&args[1], ctx)?;
            let a = BvAssertion::eq(l, r).ok_or_else(|| {
                SmtError::Unsupported("bit-vector equality width mismatch".into())
            })?;
            out.push(a);
            Ok(())
        }
        Term::App(Op::BvSlt, args) => {
            if args.len() != 2 {
                return Err(SmtError::BadArity("bvslt expects 2 arguments".into()));
            }
            let l = bv_term(&args[0], ctx)?;
            let r = bv_term(&args[1], ctx)?;
            let a = BvAssertion::slt(l, r).ok_or_else(|| {
                SmtError::Unsupported("bit-vector comparison width mismatch".into())
            })?;
            out.push(a);
            Ok(())
        }
        Term::App(Op::BvUlt, args) => {
            if args.len() != 2 {
                return Err(SmtError::BadArity("bvult expects 2 arguments".into()));
            }
            let l = bv_term(&args[0], ctx)?;
            let r = bv_term(&args[1], ctx)?;
            let a = BvAssertion::ult(l, r).ok_or_else(|| {
                SmtError::Unsupported("bit-vector comparison width mismatch".into())
            })?;
            out.push(a);
            Ok(())
        }
        Term::App(op @ (Op::BvUle | Op::BvSle), args) => {
            if args.len() != 2 {
                return Err(SmtError::BadArity("bvule/bvsle expect 2 arguments".into()));
            }
            let l = bv_term(&args[0], ctx)?;
            let r = bv_term(&args[1], ctx)?;
            let a = if *op == Op::BvUle {
                BvAssertion::ule(l, r)
            } else {
                BvAssertion::sle(l, r)
            }
            .ok_or_else(|| SmtError::Unsupported("bit-vector comparison width mismatch".into()))?;
            out.push(a);
            Ok(())
        }
        _ => Err(SmtError::Unsupported(
            "QF_BV lowering supports only conjunctions of = and bvult".into(),
        )),
    }
}

/// Lower a bit-vector term. Shifts must be by constant `#x`/`#b` literals.
fn bv_term(term: &Term, ctx: &BvCtx) -> Result<BvTerm, SmtError> {
    let width_mismatch = || SmtError::Unsupported("bit-vector width mismatch".into());
    match term {
        Term::BvLit(v, w) => BvTerm::constant(*w, *v)
            .ok_or_else(|| SmtError::Unsupported("bit-vector width out of range".into())),
        Term::Sym(name) => {
            let (id, w) = ctx.lookup(name).ok_or_else(|| {
                SmtError::Unsupported(format!("unknown bit-vector symbol {:?}", name))
            })?;
            BvTerm::var(id, w)
                .ok_or_else(|| SmtError::Unsupported("bit-vector width out of range".into()))
        }
        Term::Extract(range, arg) => {
            let a = bv_term(arg, ctx)?;
            let hi = u8::try_from(range.hi)
                .ok()
                .filter(|&h| h < 128)
                .ok_or_else(|| SmtError::Unsupported("extract index out of range".into()))?;
            let lo = u8::try_from(range.lo)
                .ok()
                .filter(|&l| l <= hi)
                .ok_or_else(|| SmtError::Unsupported("extract index out of range".into()))?;
            BvTerm::extract(a, hi, lo)
                .ok_or_else(|| SmtError::Unsupported("extract range outside operand".into()))
        }
        Term::Indexed(op, arg) => {
            let a = bv_term(arg, ctx)?;
            let width_error =
                || SmtError::Unsupported("indexed bit-vector operator width out of range".into());
            let small = |n: u32| u8::try_from(n).map_err(|_| width_error());
            match *op {
                // Rotations are taken modulo the width, so the numeral is
                // reduced first and may be any size.
                IndexedBv::RotateLeft(n) => {
                    let k = u8::try_from(n % u32::from(a.width())).map_err(|_| width_error())?;
                    bv_ops::rotate_left(a, k).ok_or_else(width_error)
                }
                IndexedBv::RotateRight(n) => {
                    let k = u8::try_from(n % u32::from(a.width())).map_err(|_| width_error())?;
                    bv_ops::rotate_right(a, k).ok_or_else(width_error)
                }
                IndexedBv::ZeroExtend(n) => {
                    bv_ops::zero_extend(a, small(n)?).ok_or_else(width_error)
                }
                IndexedBv::SignExtend(n) => {
                    bv_ops::sign_extend(a, small(n)?).ok_or_else(width_error)
                }
            }
        }
        Term::App(op, args) => {
            let need = |n: usize| -> Result<(), SmtError> {
                if args.len() != n {
                    Err(SmtError::BadArity(format!(
                        "operator expects {} arguments",
                        n
                    )))
                } else {
                    Ok(())
                }
            };
            let a0 = || bv_term(&args[0], ctx);
            let a1 = || bv_term(&args[1], ctx);
            match op {
                Op::BvNot => {
                    need(1)?;
                    BvTerm::not(a0()?).ok_or_else(width_mismatch)
                }
                Op::BvNeg => {
                    need(1)?;
                    BvTerm::neg(a0()?).ok_or_else(width_mismatch)
                }
                Op::BvAdd => {
                    need(2)?;
                    BvTerm::add(a0()?, a1()?).ok_or_else(width_mismatch)
                }
                Op::BvSub => {
                    need(2)?;
                    BvTerm::sub(a0()?, a1()?).ok_or_else(width_mismatch)
                }
                Op::BvMul => {
                    need(2)?;
                    BvTerm::mul(a0()?, a1()?).ok_or_else(width_mismatch)
                }
                Op::BvUdiv => {
                    need(2)?;
                    BvTerm::udiv(a0()?, a1()?).ok_or_else(width_mismatch)
                }
                Op::BvUrem => {
                    need(2)?;
                    BvTerm::urem(a0()?, a1()?).ok_or_else(width_mismatch)
                }
                Op::BvSdiv => {
                    need(2)?;
                    tpt_solver_core::bv_ops::sdiv(a0()?, a1()?).ok_or_else(width_mismatch)
                }
                Op::BvSrem => {
                    need(2)?;
                    tpt_solver_core::bv_ops::srem(a0()?, a1()?).ok_or_else(width_mismatch)
                }
                Op::BvSmod => {
                    need(2)?;
                    tpt_solver_core::bv_ops::smod(a0()?, a1()?).ok_or_else(width_mismatch)
                }
                Op::BvAnd => {
                    need(2)?;
                    BvTerm::and(a0()?, a1()?).ok_or_else(width_mismatch)
                }
                Op::BvOr => {
                    need(2)?;
                    BvTerm::or(a0()?, a1()?).ok_or_else(width_mismatch)
                }
                Op::BvXor => {
                    need(2)?;
                    BvTerm::xor(a0()?, a1()?).ok_or_else(width_mismatch)
                }
                Op::Concat => {
                    need(2)?;
                    BvTerm::concat(a0()?, a1()?).ok_or_else(|| {
                        SmtError::Unsupported("concatenation exceeds 128 bits".into())
                    })
                }
                Op::BvShl | Op::BvLShr => {
                    need(2)?;
                    let arg = a0()?;
                    match &args[1] {
                        // A literal amount takes the constant-shift circuit.
                        // Amounts >= any width collapse to "yield 0", so 128 is
                        // a faithful saturation point for widths <= 128.
                        Term::BvLit(v, _) => {
                            let amt = (*v).min(128) as u8;
                            if *op == Op::BvShl {
                                BvTerm::shl(arg, amt)
                            } else {
                                BvTerm::lshr(arg, amt)
                            }
                        }
                        // Any other amount is a bit-vector term of the same width.
                        other => {
                            let amount = bv_term(other, ctx)?;
                            if *op == Op::BvShl {
                                BvTerm::shl_by(arg, amount)
                            } else {
                                BvTerm::lshr_by(arg, amount)
                            }
                        }
                    }
                    .ok_or_else(width_mismatch)
                }
                _ => Err(SmtError::Unsupported(format!(
                    "operator not supported in the QF_BV subset: {:?}",
                    op
                ))),
            }
        }
        _ => Err(SmtError::Unsupported(
            "term is not a bit-vector expression".into(),
        )),
    }
}

// ---------------------------------------------------------------------------
// Array lowering (QF_AX subset)
// ---------------------------------------------------------------------------

/// A lowered QF_AX problem, ready for the core's congruence-closure engine.
#[derive(Debug, Clone)]
pub struct ArrayProblem {
    /// Number of array variables.
    pub avar_count: u32,
    /// Number of element variables.
    pub evar_count: u32,
    /// Array variable names by id.
    pub avars: Vec<String>,
    /// Element variable names by id.
    pub evars: Vec<String>,
    /// The conjunction of asserted equalities.
    pub assertions: Vec<ArrAssertion>,
}

#[derive(Default)]
struct AxParserCtx {
    avars: Vec<String>,
    evars: Vec<String>,
    aidx: HashMap<String, u32>,
    eidx: HashMap<String, u32>,
}

impl AxParserCtx {
    fn intern_elem(&mut self, name: &str) {
        if !self.eidx.contains_key(name) {
            let id = self.evars.len() as u32;
            self.evars.push(name.to_string());
            self.eidx.insert(name.to_string(), id);
        }
    }

    fn intern_arr(&mut self, name: &str) {
        if !self.aidx.contains_key(name) {
            let id = self.avars.len() as u32;
            self.avars.push(name.to_string());
            self.aidx.insert(name.to_string(), id);
        }
    }
}

fn ax_const(r: &Rational) -> Result<u64, SmtError> {
    r.to_u64().ok_or_else(|| {
        SmtError::Unsupported(
            "array element constants must be non-negative integers fitting in u64".into(),
        )
    })
}

enum AxSide {
    Elem(ElemExpr),
    Array(ArrayExpr),
}

fn collect_ax_assertions(
    term: &Term,
    ctx: &mut AxParserCtx,
    out: &mut Vec<ArrAssertion>,
) -> Result<(), SmtError> {
    match term {
        Term::App(Op::And, args) => {
            for a in args {
                collect_ax_assertions(a, ctx, out)?;
            }
            Ok(())
        }
        Term::Bool(true) => Ok(()),
        Term::App(Op::Eq, args) => {
            if args.len() != 2 {
                return Err(SmtError::BadArity("equality expects 2 arguments".into()));
            }
            collect_ax_pair(&args[0], &args[1], ctx, out, false)
        }
        Term::App(Op::Distinct, args) => {
            if args.len() < 2 {
                return Err(SmtError::BadArity(
                    "distinct expects 2 or more arguments".into(),
                ));
            }
            // `distinct` of n terms means every pair is different.
            for i in 0..args.len() {
                for j in (i + 1)..args.len() {
                    collect_ax_pair(&args[i], &args[j], ctx, out, true)?;
                }
            }
            Ok(())
        }
        Term::App(Op::Not, args) if args.len() == 1 => match &args[0] {
            Term::App(Op::Eq, eq) if eq.len() == 2 => {
                collect_ax_pair(&eq[0], &eq[1], ctx, out, true)
            }
            Term::App(Op::Distinct, ne) if ne.len() == 2 => {
                collect_ax_pair(&ne[0], &ne[1], ctx, out, false)
            }
            _ => Err(SmtError::Unsupported(
                "QF_AX lowering supports only negated equalities".into(),
            )),
        },
        _ => Err(SmtError::Unsupported(
            "QF_AX lowering supports only conjunctions of equalities and disequalities".into(),
        )),
    }
}

/// Lower `l = r` (or `l != r` when `distinct`) for two terms of the same sort.
fn collect_ax_pair(
    l: &Term,
    r: &Term,
    ctx: &mut AxParserCtx,
    out: &mut Vec<ArrAssertion>,
    distinct: bool,
) -> Result<(), SmtError> {
    match (ax_side(l, ctx)?, ax_side(r, ctx)?) {
        (AxSide::Elem(l), AxSide::Elem(r)) => {
            out.push(if distinct {
                ArrAssertion::ElemsDistinct(l, r)
            } else {
                ArrAssertion::ElemsEqual(l, r)
            });
            Ok(())
        }
        (AxSide::Array(l), AxSide::Array(r)) => {
            out.push(if distinct {
                ArrAssertion::ArraysDistinct(l, r)
            } else {
                ArrAssertion::ArraysEqual(l, r)
            });
            Ok(())
        }
        _ => Err(SmtError::Unsupported(
            "equality or disequality between an array and an element".into(),
        )),
    }
}

/// Classify and lower one side of an equality; the symbol's declared sort
/// decides whether it is an array or an element.
fn ax_side(term: &Term, ctx: &mut AxParserCtx) -> Result<AxSide, SmtError> {
    match term {
        Term::Sym(name) => {
            if let Some(&id) = ctx.aidx.get(name) {
                return Ok(AxSide::Array(ArrayExpr::AVar(id)));
            }
            if let Some(&id) = ctx.eidx.get(name) {
                return Ok(AxSide::Elem(ElemExpr::Var(id)));
            }
            Err(SmtError::Unsupported(format!(
                "unknown symbol {:?} in the array problem",
                name
            )))
        }
        Term::Num(r) => Ok(AxSide::Elem(ElemExpr::Const(ax_const(r)?))),
        Term::ConstArray(v) => {
            let val = match ax_side(v, ctx)? {
                AxSide::Elem(e) => e,
                AxSide::Array(_) => {
                    return Err(SmtError::Unsupported(
                        "const-array value must be an element".into(),
                    ))
                }
            };
            Ok(AxSide::Array(ArrayExpr::ConstArray(Box::new(val))))
        }
        Term::App(op, args) => match op {
            Op::Select => {
                if args.len() != 2 {
                    return Err(SmtError::BadArity("select expects 2 arguments".into()));
                }
                let arr = match ax_side(&args[0], ctx)? {
                    AxSide::Array(a) => a,
                    AxSide::Elem(_) => {
                        return Err(SmtError::Unsupported(
                            "select applied to a non-array term".into(),
                        ))
                    }
                };
                let idx = match ax_side(&args[1], ctx)? {
                    AxSide::Elem(e) => e,
                    AxSide::Array(_) => {
                        return Err(SmtError::Unsupported(
                            "select index must be an element".into(),
                        ))
                    }
                };
                Ok(AxSide::Elem(ElemExpr::select(arr, idx)))
            }
            Op::Store => {
                if args.len() != 3 {
                    return Err(SmtError::BadArity("store expects 3 arguments".into()));
                }
                let arr = match ax_side(&args[0], ctx)? {
                    AxSide::Array(a) => a,
                    AxSide::Elem(_) => {
                        return Err(SmtError::Unsupported("store applied to a non-array".into()))
                    }
                };
                let idx = match ax_side(&args[1], ctx)? {
                    AxSide::Elem(e) => e,
                    AxSide::Array(_) => {
                        return Err(SmtError::Unsupported(
                            "store index must be an element".into(),
                        ))
                    }
                };
                let val = match ax_side(&args[2], ctx)? {
                    AxSide::Elem(e) => e,
                    AxSide::Array(_) => {
                        return Err(SmtError::Unsupported(
                            "store value must be an element".into(),
                        ))
                    }
                };
                Ok(AxSide::Array(ArrayExpr::store(arr, idx, val)))
            }
            _ => Err(SmtError::Unsupported(
                "operator not supported in the QF_AX subset".into(),
            )),
        },
        _ => Err(SmtError::Unsupported(
            "term is not an array-theory term".into(),
        )),
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    #[test]
    fn parses_lra_unsat() {
        let src = "
(set-logic QF_LRA)
(declare-fun x () Real)
(assert (>= x 1))
(assert (<= x 0))
(check-sat)
";
        let script = parse_script(src).unwrap();
        let prob = script.to_lra().unwrap();
        // x >= 1 => -x <= -1 ; x <= 0 => x <= 0
        assert_eq!(prob.constraints.len(), 2);
        assert_eq!(prob.vars, vec!["x".to_string()]);
    }

    #[test]
    fn deeply_nested_sexp_errors_instead_of_overflowing_the_stack() {
        let n = (MAX_SEXP_DEPTH as usize) + 16;
        let src = format!("(set-logic QF_LRA){}assert{}", "(".repeat(n), ")".repeat(n));
        match parse_script(&src) {
            Err(SmtError::TooDeep) => {}
            other => panic!("expected SmtError::TooDeep, got {:?}", other),
        }
    }

    #[test]
    fn huge_push_count_errors_instead_of_exhausting_memory() {
        // Regression: the fuzzer's OOM input was `(push 22999999999999999)`.
        match parse_script("(set-logic QF_LRA)\n(push 22999999999999999)\n") {
            Err(SmtError::Unsupported(_)) => {}
            other => panic!("expected SmtError::Unsupported, got {:?}", other),
        }
    }

    #[test]
    fn sub_vec_overflow_is_a_bad_number_error_not_a_panic() {
        // `Rational` is 256-bit: push the numerator up to about 3 * 2^254, so
        // `x - y` (i.e. `x.add(y.neg())`) needs more than 256 bits.
        let m = Rational::new(i128::MAX, 1).unwrap();
        let square = m.mul(m).unwrap();
        let near_limit = square.add(square).unwrap().add(square).unwrap();
        match sub_vec(&[near_limit], &[near_limit.neg()]) {
            Err(SmtError::BadNumber(_)) => {}
            other => panic!("expected SmtError::BadNumber, got {:?}", other),
        }
    }

    #[test]
    fn lra_sat_roundtrip_via_engine() {
        let src = "
(set-logic QF_LRA)
(declare-fun x () Real)
(declare-fun y () Real)
(assert (<= x 5))
(assert (>= x 0))
(assert (<= y 5))
(assert (>= y 0))
(assert (<= (+ x y) 8))
(check-sat)
";
        let script = parse_script(src).unwrap();
        let prob = script.to_lra().unwrap();
        let (claim, verdict) = crate::reference::solve_and_check_lra(&prob.constraints, 1_000_000);
        assert_eq!(claim, tpt_solver_core::engine::SolveResult::Sat);
        assert!(verdict.is_accept());
    }

    #[test]
    fn parses_propositional_sat() {
        let src = "
(set-logic QF_SAT)
(declare-fun a () Bool)
(declare-fun b () Bool)
(assert (or a b))
(assert (not a))
(check-sat)
";
        let script = parse_script(src).unwrap();
        let prob = script.to_cnf().unwrap();
        assert!(prob.var_count >= 2);
        // Should be satisfiable (b true).
        let (claim, verdict) = crate::reference::solve_and_check_cdcl(&prob, 1_000_000);
        assert_eq!(claim, tpt_solver_core::engine::SolveResult::Sat);
        assert!(verdict.is_accept());
    }

    #[test]
    fn rejects_nonlinear() {
        let src = "
(declare-fun x () Real)
(declare-fun y () Real)
(assert (<= (* x y) 3))
(check-sat)
";
        let script = parse_script(src).unwrap();
        assert!(script.to_lra().is_err());
    }

    #[test]
    fn disjunction_is_unsupported_in_lra() {
        let src = "
(declare-fun x () Real)
(assert (or (<= x 1) (>= x 2)))
(check-sat)
";
        let script = parse_script(src).unwrap();
        assert!(matches!(script.to_lra(), Err(SmtError::Unsupported(_))));
    }

    #[test]
    fn bv_script_lowens_and_solves_sat() {
        // x + 1 == 0 at width 4 forces x = #xF; also exercises a shift.
        let src = "
(set-logic QF_BV)
(declare-fun x () (_ BitVec 4))
(assert (= (bvadd x #x1) #x0))
(assert (= (bvshl x #x1) #xe))
(check-sat)
";
        let script = parse_script(src).unwrap();
        let prob = script.to_bv().unwrap();
        assert_eq!(prob.var_count, 1);
        let (claim, verdict) =
            crate::reference::solve_and_check_bv(prob.var_count, &prob.assertions, 1_000_000);
        assert_eq!(claim, tpt_solver_core::engine::SolveResult::Sat);
        assert!(verdict.is_accept());
    }

    #[test]
    fn bv_script_variable_shift_sat() {
        // 1 << s == #x20 forces s == 5 at width 8.
        let src = "
(set-logic QF_BV)
(declare-fun s () (_ BitVec 8))
(assert (= (bvshl #x01 s) #x20))
(check-sat)
";
        let script = parse_script(src).unwrap();
        let prob = script.to_bv().unwrap();
        let (claim, verdict) =
            crate::reference::solve_and_check_bv(prob.var_count, &prob.assertions, 1_000_000);
        assert_eq!(claim, tpt_solver_core::engine::SolveResult::Sat);
        assert!(verdict.is_accept());
    }

    #[test]
    fn bv_script_variable_shift_unsat() {
        // A left shift of 1 is a power of two, so it can never equal #x03.
        let src = "
(set-logic QF_BV)
(declare-fun s () (_ BitVec 8))
(assert (= (bvshl #x01 s) #x03))
(check-sat)
";
        let script = parse_script(src).unwrap();
        let prob = script.to_bv().unwrap();
        let (claim, verdict) =
            crate::reference::solve_and_check_bv(prob.var_count, &prob.assertions, 1_000_000);
        assert_eq!(claim, tpt_solver_core::engine::SolveResult::Unsat);
        assert!(verdict.is_accept());
    }

    #[test]
    fn bv_script_unsat_with_concat_extract() {
        // concat(x, y) == 0xFF and extract(bits 7..=4) == 0x0 cannot both hold.
        let src = "
(set-logic QF_BV)
(declare-fun x () (_ BitVec 4))
(declare-fun y () (_ BitVec 4))
(assert (= (concat x y) #xff))
(assert (= ((_ extract 7 4) (concat x y)) #x0))
(check-sat)
";
        let script = parse_script(src).unwrap();
        let prob = script.to_bv().unwrap();
        assert_eq!(prob.var_count, 2);
        let (claim, verdict) =
            crate::reference::solve_and_check_bv(prob.var_count, &prob.assertions, 1_000_000);
        assert_eq!(claim, tpt_solver_core::engine::SolveResult::Unsat);
        assert!(
            verdict.is_accept(),
            "kernel should Accept the LRAT proof over the blast"
        );
    }

    #[test]
    fn ax_script_unsat_store_read_conflict() {
        let src = "
(set-logic QF_AX)
(declare-fun a () (Array Int Int))
(declare-fun i () Int)
(assert (= (select (store a i 5) i) 7))
(check-sat)
";
        let script = parse_script(src).unwrap();
        let prob = script.to_array().unwrap();
        assert_eq!(prob.avars.len(), 1);
        assert_eq!(prob.evars.len(), 1);
        let (claim, verdict) = crate::reference::solve_and_check_arrays(
            prob.avars.len() as u32,
            prob.evars.len() as u32,
            &prob.assertions,
            100_000,
        );
        assert_eq!(claim, tpt_solver_core::engine::SolveResult::Unsat);
        assert!(
            verdict.is_accept(),
            "kernel should Accept the axiom-instance certificate"
        );
    }

    #[test]
    fn ax_script_sat_with_const_array() {
        // select(constarray(7), j) == 7 for any j: SAT via the const-array axiom.
        let src = "
(set-logic QF_AX)
(declare-fun j () Int)
(assert (= (select ((as const (Array Int Int)) 7) j) 7))
(check-sat)
";
        let script = parse_script(src).unwrap();
        let prob = script.to_array().unwrap();
        let (claim, verdict) = crate::reference::solve_and_check_arrays(
            prob.avars.len() as u32,
            prob.evars.len() as u32,
            &prob.assertions,
            100_000,
        );
        assert_eq!(claim, tpt_solver_core::engine::SolveResult::Sat);
        assert!(verdict.is_accept());
    }

    #[test]
    fn unsupported_commands_are_errors_not_silent_no_ops() {
        for src in [
            "(define-fun y () Real 1.0)(assert (> y 0))",
            "(declare-sort U 0)(assert (= 1 1))",
            "(declare-fun x () Real)(get-value (x))(assert (> x 0))",
        ] {
            match parse_script(src) {
                Err(SmtError::Unsupported(_)) => {}
                other => panic!("{:?}: expected Unsupported, got {:?}", src, other),
            }
        }
    }

    #[test]
    fn malformed_declaration_and_empty_assert_are_parse_errors() {
        for src in [
            "(declare-fun x Real)(assert (> 1 0))",
            "(declare-const)(assert (> 1 0))",
            "(declare-fun)(assert (> 1 0))",
            "(declare-fun x () Real)(assert)",
        ] {
            match parse_script(src) {
                Err(SmtError::Parse(_)) => {}
                other => panic!("{:?}: expected Parse error, got {:?}", src, other),
            }
        }
    }

    #[test]
    fn ax_script_unsat_array_disequality() {
        let src = "
(set-logic QF_AX)
(declare-fun a () (Array Int Int))
(declare-fun b () (Array Int Int))
(assert (= a b))
(assert (not (= a b)))
(check-sat)
";
        let script = parse_script(src).unwrap();
        let prob = script.to_array().unwrap();
        assert!(matches!(
            prob.assertions[1],
            ArrAssertion::ArraysDistinct(..)
        ));
        let (claim, verdict) = crate::reference::solve_and_check_arrays(
            prob.avars.len() as u32,
            prob.evars.len() as u32,
            &prob.assertions,
            100_000,
        );
        assert_eq!(claim, tpt_solver_core::engine::SolveResult::Unsat);
        assert!(verdict.is_accept());
    }

    #[test]
    fn ax_distinct_of_three_terms_expands_to_every_pair() {
        let src = "
(set-logic QF_AX)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun z () Int)
(assert (distinct x y z))
(check-sat)
";
        let prob = parse_script(src).unwrap().to_array().unwrap();
        assert_eq!(prob.assertions.len(), 3);
        assert!(prob
            .assertions
            .iter()
            .all(|a| matches!(a, ArrAssertion::ElemsDistinct(..))));
    }

    #[test]
    fn ax_satisfiable_disequality_is_accepted() {
        let src = "
(set-logic QF_AX)
(declare-fun a () (Array Int Int))
(declare-fun i () Int)
(assert (distinct a (store a i 5)))
(check-sat)
";
        let prob = parse_script(src).unwrap().to_array().unwrap();
        let (claim, verdict) = crate::reference::solve_and_check_arrays(
            prob.avars.len() as u32,
            prob.evars.len() as u32,
            &prob.assertions,
            100_000,
        );
        assert_eq!(claim, tpt_solver_core::engine::SolveResult::Sat);
        assert!(verdict.is_accept());
    }

    #[test]
    fn ax_negated_non_equality_is_unsupported() {
        let src = "
(set-logic QF_AX)
(declare-fun x () Int)
(assert (not (> x 1)))
";
        let script = parse_script(src).unwrap();
        assert!(matches!(script.to_array(), Err(SmtError::Unsupported(_))));
    }

    #[test]
    fn errors_report_the_line_of_the_failing_command() {
        let unsupported =
            "(set-logic QF_LRA)\n(declare-fun x () Real)\n(define-fun y () Real 1.0)\n";
        let e = parse_script_located(unsupported).unwrap_err();
        assert_eq!(e.line, 3);
        assert!(matches!(e.error, SmtError::Unsupported(_)));

        let bodiless = "(set-logic QF_LRA)\n\n; comment\n(assert)\n";
        let e = parse_script_located(bodiless).unwrap_err();
        assert_eq!(e.line, 4);
        assert!(matches!(e.error, SmtError::Parse(_)));

        let unbalanced = "(set-logic QF_LRA)\n(assert (> 1 0)\n";
        let e = parse_script_located(unbalanced).unwrap_err();
        assert_eq!(e.line, 0, "structural errors belong to the whole document");
    }
}
