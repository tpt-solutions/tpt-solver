//! Fixed-width bit-vector theory — a practical QF_BV fragment (Phase 5).
//!
//! Terms are word-level trees over variables and constants of width 1..=128,
//! with bitwise (`and`/`or`/`xor`/`not`), two's-complement (`add`/`sub`/
//! `neg`), constant shifts, `concat`, and `extract`. Assertions are unsigned
//! equality and `<`.
//!
//! Decision procedure: **eager bit-blasting** onto the existing CDCL engine
//! ([`crate::sat`]) — the same architecture production solvers use for QF_BV.
//!
//! Certificate story (mirroring every other theory in this suite):
//!
//! * **SAT** — the bit-level model is decoded into word values
//!   ([`BvModel`]); the trusted kernel re-evaluates the *original* assertions
//!   under that model with its own independent evaluator
//!   (`tpt_solver_check::bv::check_bv_model`), so a wrong SAT answer cannot
//!   survive. The engine additionally self-checks before claiming `Sat`.
//! * **UNSAT** — the CDCL proof over the *blasted* CNF ships alongside the
//!   blast itself ([`BvUnsatCert`]); the kernel re-validates the proof
//!   clause-by-clause (`tpt_solver_check::bv::check_bv_unsat`). The residual
//!   trust surface — this file's encoder circuits — is closed by differential
//!   brute-force property testing (the `oracle` tests below), not by the
//!   kernel.
//!
//! Malformed input (bad widths, oversized extracts, inconsistent variable
//! widths) yields `None` — surfaced downstream as `Unknown`, never a panic —
//! and all traversals are iterative so adversarially deep terms cannot
//! overflow the stack.

use crate::cancel::Cancel;
use crate::engine::SolveResult;
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;

/// Maximum supported bit-vector width (fits a `u128` word).
pub const MAX_WIDTH: u8 = 128;

/// A binary bit-vector operation; operands and result share one width.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BvBinOp {
    /// Bitwise and.
    And,
    /// Bitwise or.
    Or,
    /// Bitwise exclusive or.
    Xor,
    /// Two's-complement addition (wraps mod 2^width).
    Add,
    /// Two's-complement subtraction (wraps mod 2^width).
    Sub,
    /// Multiplication (wraps mod 2^width).
    Mul,
    /// Unsigned division. A zero divisor gives the all-ones quotient, as in
    /// SMT-LIB `bvudiv`.
    Udiv,
    /// Unsigned remainder. A zero divisor gives the dividend, as in SMT-LIB
    /// `bvurem`.
    Urem,
    /// Logical left shift by the value of the right operand. An amount at
    /// least the width gives zero, as in SMT-LIB `bvshl`.
    Shl,
    /// Logical right shift by the value of the right operand. An amount at
    /// least the width gives zero, as in SMT-LIB `bvlshr`.
    Lshr,
}

/// A word-level bit-vector term.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BvTerm {
    /// A variable of fixed width; ids are dense in `0..var_count`.
    Var {
        /// Dense variable id.
        id: u32,
        /// Width in bits, `1..=128`.
        width: u8,
    },
    /// A constant, stored masked to `width` bits.
    Const {
        /// Width in bits, `1..=128`.
        width: u8,
        /// The masked constant value.
        value: u128,
    },
    /// Bitwise negation.
    Not {
        /// Operand.
        arg: Box<BvTerm>,
    },
    /// Two's-complement negation (wraps).
    Neg {
        /// Operand.
        arg: Box<BvTerm>,
    },
    /// A binary operation over same-width operands.
    BinOp {
        /// Which operation.
        op: BvBinOp,
        /// Left operand.
        lhs: Box<BvTerm>,
        /// Right operand.
        rhs: Box<BvTerm>,
    },
    /// Shift by a constant amount: logical left if `left`, else logical
    /// right; shifting by `>= width` yields zero.
    Shift {
        /// `true` for left shift, `false` for logical right shift.
        left: bool,
        /// Operand.
        arg: Box<BvTerm>,
        /// Shift amount.
        amount: u8,
    },
    /// Concatenation: low bits are `lo`, high bits are `hi`.
    Concat {
        /// High part.
        hi: Box<BvTerm>,
        /// Low part.
        lo: Box<BvTerm>,
    },
    /// Extraction of bits `lo..=hi` (inclusive).
    Extract {
        /// Operand.
        arg: Box<BvTerm>,
        /// Highest extracted bit index.
        hi: u8,
        /// Lowest extracted bit index.
        lo: u8,
    },
}

/// Mask with the low `w` bits set (`w` in `1..=128`).
#[inline]
pub(crate) fn mask(w: u8) -> u128 {
    if w >= MAX_WIDTH {
        u128::MAX
    } else {
        (1u128 << w) - 1
    }
}

fn width_ok(w: u8) -> bool {
    (1..=MAX_WIDTH).contains(&w)
}

impl BvTerm {
    /// A variable of `width` bits; `None` if the width is out of range.
    pub fn var(id: u32, width: u8) -> Option<BvTerm> {
        if width_ok(width) {
            Some(BvTerm::Var { id, width })
        } else {
            None
        }
    }

    /// A constant of `width` bits; `value` is masked to the width.
    pub fn constant(width: u8, value: u128) -> Option<BvTerm> {
        if width_ok(width) {
            Some(BvTerm::Const {
                width,
                value: value & mask(width),
            })
        } else {
            None
        }
    }

    /// The width of this term in bits.
    pub fn width(&self) -> u8 {
        match self {
            BvTerm::Var { width, .. } | BvTerm::Const { width, .. } => *width,
            BvTerm::Not { arg } | BvTerm::Neg { arg } => arg.width(),
            BvTerm::BinOp { lhs, .. } => lhs.width(),
            BvTerm::Shift { arg, .. } => arg.width(),
            BvTerm::Concat { hi, lo } => hi.width().saturating_add(lo.width()),
            BvTerm::Extract { hi, lo, .. } => hi.saturating_sub(*lo) + 1,
        }
    }

    fn boxed_bin(op: BvBinOp, lhs: BvTerm, rhs: BvTerm) -> Option<BvTerm> {
        if width_ok(lhs.width()) && lhs.width() == rhs.width() {
            Some(BvTerm::BinOp {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            })
        } else {
            None
        }
    }

    /// Bitwise and of two same-width terms.
    pub fn and(lhs: BvTerm, rhs: BvTerm) -> Option<BvTerm> {
        BvTerm::boxed_bin(BvBinOp::And, lhs, rhs)
    }

    /// Bitwise or of two same-width terms.
    pub fn or(lhs: BvTerm, rhs: BvTerm) -> Option<BvTerm> {
        BvTerm::boxed_bin(BvBinOp::Or, lhs, rhs)
    }

    /// Bitwise exclusive or of two same-width terms.
    pub fn xor(lhs: BvTerm, rhs: BvTerm) -> Option<BvTerm> {
        BvTerm::boxed_bin(BvBinOp::Xor, lhs, rhs)
    }

    /// Wrapping addition of two same-width terms.
    #[allow(clippy::should_implement_trait)]
    pub fn add(lhs: BvTerm, rhs: BvTerm) -> Option<BvTerm> {
        BvTerm::boxed_bin(BvBinOp::Add, lhs, rhs)
    }

    /// Wrapping subtraction of two same-width terms.
    #[allow(clippy::should_implement_trait)]
    pub fn sub(lhs: BvTerm, rhs: BvTerm) -> Option<BvTerm> {
        BvTerm::boxed_bin(BvBinOp::Sub, lhs, rhs)
    }

    /// Multiplication modulo `2^width`; `None` on a width mismatch. The name
    /// matches `add` and `sub`, so the trait-confusion lint is allowed here.
    #[allow(clippy::should_implement_trait)]
    pub fn mul(lhs: BvTerm, rhs: BvTerm) -> Option<BvTerm> {
        BvTerm::boxed_bin(BvBinOp::Mul, lhs, rhs)
    }

    /// Unsigned division of two same-width terms (SMT-LIB `bvudiv`).
    pub fn udiv(lhs: BvTerm, rhs: BvTerm) -> Option<BvTerm> {
        BvTerm::boxed_bin(BvBinOp::Udiv, lhs, rhs)
    }

    /// Unsigned remainder of two same-width terms (SMT-LIB `bvurem`).
    pub fn urem(lhs: BvTerm, rhs: BvTerm) -> Option<BvTerm> {
        BvTerm::boxed_bin(BvBinOp::Urem, lhs, rhs)
    }

    /// Logical left shift of `lhs` by the value of `amount` (SMT-LIB `bvshl`).
    /// Both operands must have the same width.
    pub fn shl_by(lhs: BvTerm, amount: BvTerm) -> Option<BvTerm> {
        BvTerm::boxed_bin(BvBinOp::Shl, lhs, amount)
    }

    /// Logical right shift of `lhs` by the value of `amount` (SMT-LIB
    /// `bvlshr`). Both operands must have the same width.
    pub fn lshr_by(lhs: BvTerm, amount: BvTerm) -> Option<BvTerm> {
        BvTerm::boxed_bin(BvBinOp::Lshr, lhs, amount)
    }

    /// Bitwise negation.
    #[allow(clippy::should_implement_trait)]
    pub fn not(arg: BvTerm) -> Option<BvTerm> {
        if width_ok(arg.width()) {
            Some(BvTerm::Not { arg: Box::new(arg) })
        } else {
            None
        }
    }

    /// Two's-complement negation.
    #[allow(clippy::should_implement_trait)]
    pub fn neg(arg: BvTerm) -> Option<BvTerm> {
        if width_ok(arg.width()) {
            Some(BvTerm::Neg { arg: Box::new(arg) })
        } else {
            None
        }
    }

    /// Logical left shift by a constant amount (`>= width` yields zero).
    #[allow(clippy::should_implement_trait)]
    pub fn shl(arg: BvTerm, amount: u8) -> Option<BvTerm> {
        if width_ok(arg.width()) {
            Some(BvTerm::Shift {
                left: true,
                arg: Box::new(arg),
                amount,
            })
        } else {
            None
        }
    }

    /// Logical right shift by a constant amount (`>= width` yields zero).
    pub fn lshr(arg: BvTerm, amount: u8) -> Option<BvTerm> {
        if width_ok(arg.width()) {
            Some(BvTerm::Shift {
                left: false,
                arg: Box::new(arg),
                amount,
            })
        } else {
            None
        }
    }

    /// Concatenation; combined width must be at most [`MAX_WIDTH`].
    pub fn concat(hi: BvTerm, lo: BvTerm) -> Option<BvTerm> {
        let total = hi.width().saturating_add(lo.width());
        if width_ok(hi.width()) && width_ok(lo.width()) && total <= MAX_WIDTH {
            Some(BvTerm::Concat {
                hi: Box::new(hi),
                lo: Box::new(lo),
            })
        } else {
            None
        }
    }

    /// Extract bits `lo..=hi`; requires `lo <= hi < arg.width()`.
    pub fn extract(arg: BvTerm, hi: u8, lo: u8) -> Option<BvTerm> {
        if width_ok(arg.width()) && lo <= hi && hi < arg.width() {
            Some(BvTerm::Extract {
                arg: Box::new(arg),
                hi,
                lo,
            })
        } else {
            None
        }
    }
}

/// An assertion of the bit-vector problem: a comparison of two same-width
/// terms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BvAssertion {
    /// `lhs == rhs` (bitwise equality).
    Eq(BvTerm, BvTerm),
    /// `lhs < rhs` (unsigned).
    Ult(BvTerm, BvTerm),
    /// `lhs < rhs` (two's-complement signed).
    Slt(BvTerm, BvTerm),
    /// `lhs <= rhs` (unsigned). Encoded as the negation of `rhs < lhs`.
    Ule(BvTerm, BvTerm),
    /// `lhs <= rhs` (two's-complement signed). Encoded as the negation of `rhs < lhs`.
    Sle(BvTerm, BvTerm),
}

impl BvAssertion {
    /// Build an unsigned `<=` assertion; `None` on a width mismatch.
    pub fn ule(lhs: BvTerm, rhs: BvTerm) -> Option<BvAssertion> {
        if lhs.width() == rhs.width() {
            Some(BvAssertion::Ule(lhs, rhs))
        } else {
            None
        }
    }

    /// Build a signed `<=` assertion; `None` on a width mismatch.
    pub fn sle(lhs: BvTerm, rhs: BvTerm) -> Option<BvAssertion> {
        if lhs.width() == rhs.width() {
            Some(BvAssertion::Sle(lhs, rhs))
        } else {
            None
        }
    }

    /// Build an equality assertion; `None` on a width mismatch.
    pub fn eq(lhs: BvTerm, rhs: BvTerm) -> Option<BvAssertion> {
        if lhs.width() == rhs.width() {
            Some(BvAssertion::Eq(lhs, rhs))
        } else {
            None
        }
    }

    /// Build an unsigned less-than assertion; `None` on a width mismatch.
    pub fn ult(lhs: BvTerm, rhs: BvTerm) -> Option<BvAssertion> {
        if lhs.width() == rhs.width() {
            Some(BvAssertion::Ult(lhs, rhs))
        } else {
            None
        }
    }

    /// Build a signed less-than assertion; `None` on a width mismatch.
    pub fn slt(lhs: BvTerm, rhs: BvTerm) -> Option<BvAssertion> {
        if lhs.width() == rhs.width() {
            Some(BvAssertion::Slt(lhs, rhs))
        } else {
            None
        }
    }
}

/// Evaluate a term under an assignment (`env[id]` = value).
///
/// Returns `None` for malformed terms or out-of-range variable ids.
/// Iterative (explicit stack): adversarially deep terms cannot overflow
/// the call stack.
pub fn eval_bv(term: &BvTerm, env: &[u128]) -> Option<u128> {
    enum Item<'a> {
        Enter(&'a BvTerm),
        Merge(&'a BvTerm),
    }
    fn addr(t: &BvTerm) -> usize {
        t as *const BvTerm as usize
    }
    // Compute a node's value from its children's completed results.
    fn compute(t: &BvTerm, env: &[u128], done: &BTreeMap<usize, u128>) -> Option<u128> {
        let kid = |c: &BvTerm| done.get(&addr(c)).copied();
        match t {
            BvTerm::Var { id, .. } => env_get(env, *id).copied(),
            BvTerm::Const { value, .. } => Some(*value),
            BvTerm::Not { arg } => Some((!kid(arg)?) & mask(arg.width())),
            BvTerm::Neg { arg } => Some(kid(arg)?.wrapping_neg() & mask(arg.width())),
            BvTerm::BinOp { op, lhs, rhs } => {
                let (l, r) = (kid(lhs)?, kid(rhs)?);
                let w = lhs.width();
                match op {
                    BvBinOp::And => Some(l & r),
                    BvBinOp::Or => Some(l | r),
                    BvBinOp::Xor => Some(l ^ r),
                    BvBinOp::Add => Some(l.wrapping_add(r) & mask(w)),
                    BvBinOp::Sub => Some(l.wrapping_sub(r) & mask(w)),
                    BvBinOp::Mul => Some(l.wrapping_mul(r) & mask(w)),
                    BvBinOp::Udiv => Some(if r == 0 { mask(w) } else { l / r }),
                    BvBinOp::Urem => Some(if r == 0 { l } else { l % r }),
                    BvBinOp::Shl => Some(if r >= u128::from(w) {
                        0
                    } else {
                        (l << r) & mask(w)
                    }),
                    BvBinOp::Lshr => Some(if r >= u128::from(w) { 0 } else { l >> r }),
                }
            }
            BvTerm::Shift {
                left, arg, amount, ..
            } => {
                let w = arg.width();
                let amt = *amount as u32;
                if amt >= w as u32 {
                    Some(0)
                } else if *left {
                    Some((kid(arg)? << amt) & mask(w))
                } else {
                    Some(kid(arg)? >> amt)
                }
            }
            BvTerm::Extract { arg, hi, lo } => {
                if *hi >= arg.width() || *lo > *hi {
                    return None;
                }
                Some((kid(arg)? >> *lo) & mask(*hi - *lo + 1))
            }
            BvTerm::Concat { hi, lo } => Some((kid(hi)? << lo.width()) | kid(lo)?),
        }
    }

    let mut stack = alloc::vec![Item::Enter(term)];
    let mut done: BTreeMap<usize, u128> = BTreeMap::new();
    while let Some(item) = stack.pop() {
        match item {
            Item::Enter(t) => match t {
                BvTerm::Var { .. } | BvTerm::Const { .. } => {
                    let v = compute(t, env, &done)?;
                    done.insert(addr(t), v);
                }
                _ => {
                    stack.push(Item::Merge(t));
                    match t {
                        BvTerm::Not { arg } | BvTerm::Neg { arg } => stack.push(Item::Enter(arg)),
                        BvTerm::BinOp { lhs, rhs, .. } => {
                            stack.push(Item::Enter(rhs));
                            stack.push(Item::Enter(lhs));
                        }
                        BvTerm::Shift { arg, .. } | BvTerm::Extract { arg, .. } => {
                            stack.push(Item::Enter(arg))
                        }
                        BvTerm::Concat { hi, lo } => {
                            stack.push(Item::Enter(lo));
                            stack.push(Item::Enter(hi));
                        }
                        _ => {}
                    }
                }
            },
            Item::Merge(t) => {
                let v = compute(t, env, &done)?;
                done.insert(addr(t), v);
            }
        }
    }
    done.get(&addr(term)).copied()
}

fn env_get(env: &[u128], id: u32) -> Option<&u128> {
    env.get(id as usize)
}

/// Does `a` hold under the word assignment `values`?
fn assertion_holds(a: &BvAssertion, values: &[u128]) -> Option<bool> {
    match a {
        BvAssertion::Eq(l, r) => Some(eval_bv(l, values)? == eval_bv(r, values)?),
        BvAssertion::Ult(l, r) => Some(eval_bv(l, values)? < eval_bv(r, values)?),
        BvAssertion::Slt(l, r) => {
            let w = l.width();
            Some(signed_value(eval_bv(l, values)?, w) < signed_value(eval_bv(r, values)?, w))
        }
        BvAssertion::Ule(l, r) => Some(eval_bv(l, values)? <= eval_bv(r, values)?),
        BvAssertion::Sle(l, r) => {
            let w = l.width();
            Some(signed_value(eval_bv(l, values)?, w) <= signed_value(eval_bv(r, values)?, w))
        }
    }
}

/// The two's-complement value of the `width`-bit pattern `raw`.
fn signed_value(raw: u128, width: u8) -> i128 {
    let w = u32::from(width);
    if w == 0 || w >= 128 {
        // A 128-bit pattern is already the right two's-complement value.
        return raw as i128;
    }
    if ((raw >> (w - 1)) & 1) == 0 {
        raw as i128
    } else {
        raw as i128 - (1i128 << w)
    }
}

/// The CNF produced by bit-blasting, plus everything needed to decode a model.
#[derive(Clone, Debug)]
pub struct BlastedBv {
    /// Number of SAT variables in the encoding.
    pub var_count: u32,
    /// The encoded clauses (DIMACS-style signed literals).
    pub clauses: Vec<Vec<i32>>,
    /// Per problem-variable bit literals (LSB first), indexed by variable id.
    pub var_bits: Vec<Vec<i32>>,
}

struct Blaster {
    next_var: u32,
    clauses: Vec<Vec<i32>>,
    memo: BTreeMap<BvTerm, Vec<i32>>,
}

impl Blaster {
    fn new() -> Blaster {
        // Variable 1 is pinned false and shared as the constant wire; its
        // negation is the canonical `true` literal.
        Blaster {
            next_var: 2,
            clauses: vec![vec![-1]],
            memo: BTreeMap::new(),
        }
    }

    fn fresh(&mut self) -> i32 {
        let v = self.next_var;
        self.next_var += 1;
        v as i32
    }

    fn false_lit(&self) -> i32 {
        // Variable 1 is pinned false by a unit clause; its positive literal
        // therefore evaluates to false.
        1
    }

    fn true_lit(&self) -> i32 {
        -1
    }

    fn unit(&mut self, l: i32) {
        self.clauses.push(vec![l]);
    }

    fn g_not(&mut self, a: i32) -> i32 {
        let z = self.fresh();
        self.clauses.push(vec![-z, -a]);
        self.clauses.push(vec![z, a]);
        z
    }

    fn g_and(&mut self, a: i32, b: i32) -> i32 {
        let z = self.fresh();
        self.clauses.push(vec![-z, a]);
        self.clauses.push(vec![-z, b]);
        self.clauses.push(vec![z, -a, -b]);
        z
    }

    fn g_or(&mut self, a: i32, b: i32) -> i32 {
        let z = self.fresh();
        self.clauses.push(vec![z, -a]);
        self.clauses.push(vec![z, -b]);
        self.clauses.push(vec![-z, a, b]);
        z
    }

    fn g_xor(&mut self, a: i32, b: i32) -> i32 {
        let z = self.fresh();
        self.clauses.push(vec![-a, -b, -z]);
        self.clauses.push(vec![a, b, -z]);
        self.clauses.push(vec![a, -b, z]);
        self.clauses.push(vec![-a, b, z]);
        z
    }

    /// Shift-and-add multiplication, truncated to the operand width. Row `i`
    /// is `l` shifted left by `i` and gated by bit `i` of `r`.
    fn mul_bits(&mut self, l: &[i32], r: &[i32]) -> Vec<i32> {
        let w = l.len().min(r.len());
        let mut acc = vec![self.false_lit(); w];
        for i in 0..w {
            let mut row = vec![self.false_lit(); w];
            for k in i..w {
                row[k] = self.g_and(l[k - i], r[i]);
            }
            acc = self.add_bits(&acc, &row, self.false_lit());
        }
        acc
    }

    /// Ripple-carry addition of two equal-length bit vectors.
    fn add_bits(&mut self, x: &[i32], y: &[i32], carry_in: i32) -> Vec<i32> {
        let mut out = Vec::with_capacity(x.len());
        let mut c = carry_in;
        for k in 0..x.len() {
            let t = self.g_xor(x[k], y[k]);
            let s = self.g_xor(t, c);
            let c1 = self.g_and(x[k], y[k]);
            let c2 = self.g_and(t, c);
            c = self.g_or(c1, c2);
            out.push(s);
        }
        out
    }

    fn const_bits(&self, w: usize, value: u128) -> Vec<i32> {
        (0..w)
            .map(|k| {
                if (value >> k) & 1 == 1 {
                    self.true_lit()
                } else {
                    self.false_lit()
                }
            })
            .collect()
    }

    fn neg_bits(&mut self, x: &[i32]) -> Vec<i32> {
        let inverted: Vec<i32> = x.iter().map(|&b| self.g_not(b)).collect();
        let one = self.const_bits(x.len(), 1);
        self.add_bits(&inverted, &one, self.false_lit())
    }

    /// A multiplexer: `if sel { a } else { b }`.
    fn g_mux(&mut self, sel: i32, a: i32, b: i32) -> i32 {
        let t = self.g_and(sel, a);
        let nsel = self.g_not(sel);
        let f = self.g_and(nsel, b);
        self.g_or(t, f)
    }

    /// Logical shift of `x` by the unsigned value of `amt`, as a barrel
    /// shifter: stage `i` shifts by `2^i` when bit `i` of `amt` is set. An
    /// amount of at least `x.len()` gives zero without a separate check: the
    /// stages shift by the set bits of `amt`, which add up to the amount, so
    /// every bit is shifted out.
    fn var_shift_bits(&mut self, x: &[i32], amt: &[i32], left: bool) -> Vec<i32> {
        let w = x.len();
        let mut cur = x.to_vec();
        for (i, &sel) in amt.iter().enumerate() {
            // `d` is 2^i, saturated: a stage with `d >= w` moves every bit out.
            let d = if i < usize::BITS as usize {
                1usize << i
            } else {
                usize::MAX
            };
            let zero = self.false_lit();
            let shifted: Vec<i32> = (0..w)
                .map(|j| {
                    let src = if left {
                        j.checked_sub(d)
                    } else {
                        j.checked_add(d).filter(|&k| k < w)
                    };
                    src.map_or(zero, |k| cur[k])
                })
                .collect();
            cur = (0..w)
                .map(|j| self.g_mux(sel, shifted[j], cur[j]))
                .collect();
        }
        cur
    }

    /// Unsigned restoring division. Returns `(quotient, remainder)`.
    ///
    /// Each step shifts the partial remainder left, brings in the next bit of
    /// the dividend, and subtracts the divisor when that does not borrow. The
    /// partial remainder stays below the divisor, so it needs one bit beyond
    /// the width. For a zero divisor every step subtracts zero, which gives the
    /// all-ones quotient and the dividend as remainder (SMT-LIB conventions).
    fn udiv_bits(&mut self, n: &[i32], d: &[i32]) -> (Vec<i32>, Vec<i32>) {
        let w = n.len();
        let fl = self.false_lit();
        let tl = self.true_lit();
        let mut d_ext: Vec<i32> = d.to_vec();
        d_ext.push(fl);
        let not_d: Vec<i32> = d_ext.iter().map(|&b| -b).collect();
        let mut rem: Vec<i32> = vec![fl; w + 1];
        let mut quotient = vec![fl; w];
        for i in (0..w).rev() {
            // shifted = (rem << 1) | n[i], in w + 1 bits.
            let mut shifted = Vec::with_capacity(w + 1);
            shifted.push(n[i]);
            shifted.extend_from_slice(&rem[..w]);
            // shifted - d, modulo 2^(w+1), and whether shifted < d.
            let diff = self.add_bits(&shifted, &not_d, tl);
            let below = self.ult_lit(&shifted, &d_ext);
            let ge = -below;
            quotient[i] = ge;
            let mut next = Vec::with_capacity(w + 1);
            for k in 0..=w {
                let take = self.g_and(ge, diff[k]);
                let keep = self.g_and(below, shifted[k]);
                next.push(self.g_or(take, keep));
            }
            rem = next;
        }
        (quotient, rem[..w].to_vec())
    }

    /// The bits of a signed comparison: flipping the sign bit turns `<s` into
    /// `<u`. Negating a literal is free in CNF, so no clauses are added.
    fn sign_flipped(bits: &[i32]) -> Vec<i32> {
        let mut out = bits.to_vec();
        if let Some(sign) = out.last_mut() {
            *sign = -*sign;
        }
        out
    }

    /// Bit-blast `t`, allocating variable bits on first encounter. Iterative;
    /// shared subterms are memoized structurally.
    fn term(&mut self, root: &BvTerm, var_bits: &mut [Vec<i32>]) -> Option<Vec<i32>> {
        enum Item<'a> {
            Enter(&'a BvTerm),
            Merge(&'a BvTerm),
        }
        fn addr(t: &BvTerm) -> usize {
            t as *const BvTerm as usize
        }
        if let Some(b) = self.memo.get(root) {
            return Some(b.clone());
        }
        let mut stack = alloc::vec![Item::Enter(root)];
        let mut done: BTreeMap<usize, Vec<i32>> = BTreeMap::new();
        while let Some(item) = stack.pop() {
            match item {
                Item::Enter(t) => {
                    if done.contains_key(&addr(t)) {
                        continue; // duplicate child within this traversal
                    }
                    if let Some(b) = self.memo.get(t) {
                        // Cross-assertion memo hit: seed this traversal's map
                        // so parents can find the child's bits.
                        let b = b.clone();
                        done.insert(addr(t), b);
                        continue;
                    }
                    match t {
                        BvTerm::Var { id, width } => {
                            let id = *id as usize;
                            let w = *width as usize;
                            match var_bits.get(id) {
                                None => return None,
                                Some(existing) if !existing.is_empty() && existing.len() != w => {
                                    return None; // inconsistent width for one id
                                }
                                _ => {}
                            }
                            let bits: Vec<i32> = (0..w).map(|_| self.fresh()).collect();
                            var_bits[id] = bits.clone();
                            self.memo.insert(t.clone(), bits.clone());
                            done.insert(addr(t), bits);
                        }
                        BvTerm::Const { width, value } => {
                            let bits = self.const_bits(*width as usize, *value);
                            self.memo.insert(t.clone(), bits.clone());
                            done.insert(addr(t), bits);
                        }
                        _ => {
                            stack.push(Item::Merge(t));
                            match t {
                                BvTerm::Not { arg } | BvTerm::Neg { arg } => {
                                    stack.push(Item::Enter(arg))
                                }
                                BvTerm::BinOp { lhs, rhs, .. } => {
                                    stack.push(Item::Enter(rhs));
                                    stack.push(Item::Enter(lhs));
                                }
                                BvTerm::Shift { arg, .. } | BvTerm::Extract { arg, .. } => {
                                    stack.push(Item::Enter(arg))
                                }
                                BvTerm::Concat { hi, lo } => {
                                    stack.push(Item::Enter(lo));
                                    stack.push(Item::Enter(hi));
                                }
                                _ => {}
                            }
                        }
                    }
                }
                Item::Merge(t) => {
                    let bits = self.merge_bits(t, &done)?;
                    done.insert(addr(t), bits.clone());
                    self.memo.insert(t.clone(), bits);
                }
            }
        }
        self.memo.get(root).cloned()
    }
}

impl Blaster {
    /// Build output bits for a composite node from its children's bits.
    fn merge_bits(&mut self, t: &BvTerm, done: &BTreeMap<usize, Vec<i32>>) -> Option<Vec<i32>> {
        let kid = |d: &BTreeMap<usize, Vec<i32>>, c: &BvTerm| -> Option<Vec<i32>> {
            d.get(&(c as *const BvTerm as usize)).cloned()
        };
        match t {
            BvTerm::Not { arg } => {
                let a = kid(done, arg)?;
                let mut out = Vec::with_capacity(a.len());
                for b in a {
                    out.push(self.g_not(b));
                }
                Some(out)
            }
            BvTerm::Neg { arg } => Some(self.neg_bits(&kid(done, arg)?)),
            BvTerm::BinOp { op, lhs, rhs } => {
                let (l, r) = (kid(done, lhs)?, kid(done, rhs)?);
                match op {
                    BvBinOp::Add => Some(self.add_bits(&l, &r, self.false_lit())),
                    BvBinOp::Sub => {
                        let nr = self.neg_bits(&r);
                        Some(self.add_bits(&l, &nr, self.false_lit()))
                    }
                    BvBinOp::Mul => Some(self.mul_bits(&l, &r)),
                    BvBinOp::Udiv => Some(self.udiv_bits(&l, &r).0),
                    BvBinOp::Urem => Some(self.udiv_bits(&l, &r).1),
                    BvBinOp::Shl => Some(self.var_shift_bits(&l, &r, true)),
                    BvBinOp::Lshr => Some(self.var_shift_bits(&l, &r, false)),
                    BvBinOp::And | BvBinOp::Or | BvBinOp::Xor => {
                        let mut out = Vec::with_capacity(l.len());
                        for k in 0..l.len().min(r.len()) {
                            out.push(match op {
                                BvBinOp::And => self.g_and(l[k], r[k]),
                                BvBinOp::Or => self.g_or(l[k], r[k]),
                                _ => self.g_xor(l[k], r[k]),
                            });
                        }
                        if out.len() != l.len() {
                            None
                        } else {
                            Some(out)
                        }
                    }
                }
            }
            BvTerm::Shift {
                left, arg, amount, ..
            } => {
                let a = kid(done, arg)?;
                let w = a.len();
                let amt = *amount as usize;
                let mut out = Vec::with_capacity(w);
                for k in 0..w {
                    if *left {
                        out.push(if k >= amt {
                            a[k - amt]
                        } else {
                            self.false_lit()
                        });
                    } else {
                        out.push(if k + amt < w {
                            a[k + amt]
                        } else {
                            self.false_lit()
                        });
                    }
                }
                Some(out)
            }
            BvTerm::Extract { arg, hi, lo } => {
                let a = kid(done, arg)?;
                let h = *hi as usize;
                let l = *lo as usize;
                if h >= a.len() || l > h {
                    return None;
                }
                Some(a[l..=h].to_vec())
            }
            BvTerm::Concat { hi, lo } => {
                let (h, l) = (kid(done, hi)?, kid(done, lo)?);
                let mut out = l;
                out.extend(h);
                Some(out)
            }
            _ => None,
        }
    }

    /// Encode `x == y` over already-blasted bit vectors.
    fn blast_eq(&mut self, x: &[i32], y: &[i32]) {
        for k in 0..x.len().min(y.len()) {
            self.clauses.push(vec![-x[k], y[k]]);
            self.clauses.push(vec![x[k], -y[k]]);
        }
    }

    /// A literal that is true exactly when `x == y`.
    fn eq_lit(&mut self, x: &[i32], y: &[i32]) -> i32 {
        let mut acc = self.true_lit();
        for k in 0..x.len().min(y.len()) {
            let d = self.g_xor(x[k], y[k]);
            let same = self.g_not(d);
            acc = self.g_and(acc, same);
        }
        acc
    }

    /// A literal that is true exactly when `x <u y`.
    fn ult_lit(&mut self, x: &[i32], y: &[i32]) -> i32 {
        let mut e = self.true_lit();
        let mut acc = self.false_lit();
        for k in (0..x.len()).rev() {
            let nx = self.g_not(x[k]);
            let t = self.g_and(e, nx);
            let d = self.g_and(t, y[k]);
            acc = self.g_or(acc, d);
            let x1 = self.g_xor(x[k], y[k]);
            let xnor = self.g_not(x1);
            e = self.g_and(e, xnor);
        }
        acc
    }

    /// Tseitin-encodes `f`, returning a literal equivalent to it.
    fn formula_lit(&mut self, f: &BvFormula, var_bits: &mut [Vec<i32>]) -> Option<i32> {
        Some(match f {
            BvFormula::Const(true) => self.true_lit(),
            BvFormula::Const(false) => self.false_lit(),
            BvFormula::Atom(BvAssertion::Eq(l, r)) => {
                let lb = self.term(l, var_bits)?;
                let rb = self.term(r, var_bits)?;
                if lb.len() != rb.len() {
                    return None;
                }
                self.eq_lit(&lb, &rb)
            }
            BvFormula::Atom(BvAssertion::Ult(l, r)) => {
                let lb = self.term(l, var_bits)?;
                let rb = self.term(r, var_bits)?;
                if lb.len() != rb.len() {
                    return None;
                }
                self.ult_lit(&lb, &rb)
            }
            BvFormula::Atom(BvAssertion::Slt(l, r)) => {
                let lb = self.term(l, var_bits)?;
                let rb = self.term(r, var_bits)?;
                if lb.len() != rb.len() {
                    return None;
                }
                self.ult_lit(&Self::sign_flipped(&lb), &Self::sign_flipped(&rb))
            }
            BvFormula::Atom(BvAssertion::Ule(l, r)) => {
                let lb = self.term(l, var_bits)?;
                let rb = self.term(r, var_bits)?;
                if lb.len() != rb.len() {
                    return None;
                }
                -self.ult_lit(&rb, &lb)
            }
            BvFormula::Atom(BvAssertion::Sle(l, r)) => {
                let lb = self.term(l, var_bits)?;
                let rb = self.term(r, var_bits)?;
                if lb.len() != rb.len() {
                    return None;
                }
                -self.ult_lit(&Self::sign_flipped(&rb), &Self::sign_flipped(&lb))
            }
            BvFormula::Not(inner) => -self.formula_lit(inner, var_bits)?,
            BvFormula::And(parts) => {
                let mut acc = self.true_lit();
                for part in parts {
                    let lit = self.formula_lit(part, var_bits)?;
                    acc = self.g_and(acc, lit);
                }
                acc
            }
            BvFormula::Or(parts) => {
                let mut acc = self.false_lit();
                for part in parts {
                    let lit = self.formula_lit(part, var_bits)?;
                    acc = self.g_or(acc, lit);
                }
                acc
            }
        })
    }

    /// Encode `x <u y` via an equality-chain comparator.
    fn blast_ult(&mut self, x: &[i32], y: &[i32]) {
        let mut e = self.true_lit();
        let mut acc: Option<i32> = None;
        for k in (0..x.len()).rev() {
            // Strict-less decided at bit k: all higher bits equal so far,
            // x_k false, y_k true.
            let nx = self.g_not(x[k]);
            let t = self.g_and(e, nx);
            let d = self.g_and(t, y[k]);
            acc = Some(match acc {
                None => d,
                Some(a) => self.g_or(a, d),
            });
            let x1 = self.g_xor(x[k], y[k]);
            let xnor = self.g_not(x1);
            e = self.g_and(e, xnor);
        }
        match acc {
            Some(lt) => self.unit(lt),
            None => self.unit(self.false_lit()),
        }
    }
}

/// A Boolean combination of bit-vector atoms. Each top-level formula must
/// hold. Atoms are the same equalities and unsigned comparisons as
/// [`BvAssertion`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BvFormula {
    /// A constant.
    Const(bool),
    /// An equality or an unsigned comparison.
    Atom(BvAssertion),
    /// Negation.
    Not(Box<BvFormula>),
    /// Conjunction. The empty conjunction is true.
    And(Vec<BvFormula>),
    /// Disjunction. The empty disjunction is false.
    Or(Vec<BvFormula>),
}

/// Bit-blast a conjunction of Boolean formulas into CNF. Returns `None` on
/// malformed input, as [`blast_bv`] does. The atoms are simplified first (see
/// [`crate::bv_simplify`]).
pub fn blast_formulas(var_count: u32, formulas: &[BvFormula]) -> Option<BlastedBv> {
    let atoms: Vec<BvAssertion> = formulas.iter().flat_map(atoms_of).cloned().collect();
    if !crate::bv_simplify::vars_consistent(&atoms, var_count) {
        return None;
    }
    let simplified: Vec<BvFormula> = formulas
        .iter()
        .map(crate::bv_simplify::simplify_formula)
        .collect();
    blast_formulas_unsimplified(var_count, &simplified)
}

/// The atoms of a formula, for the well-formedness check.
fn atoms_of(f: &BvFormula) -> Vec<&BvAssertion> {
    fn go<'a>(f: &'a BvFormula, out: &mut Vec<&'a BvAssertion>) {
        match f {
            BvFormula::Const(_) => {}
            BvFormula::Atom(a) => out.push(a),
            BvFormula::Not(inner) => go(inner, out),
            BvFormula::And(parts) | BvFormula::Or(parts) => {
                for p in parts {
                    go(p, out);
                }
            }
        }
    }
    let mut out = Vec::new();
    go(f, &mut out);
    out
}

/// [`blast_formulas`] without simplification. Kept for differential tests.
pub fn blast_formulas_unsimplified(var_count: u32, formulas: &[BvFormula]) -> Option<BlastedBv> {
    let mut blaster = Blaster::new();
    let mut var_bits: Vec<Vec<i32>> = vec![Vec::new(); var_count as usize];
    for f in formulas {
        let lit = blaster.formula_lit(f, &mut var_bits)?;
        blaster.unit(lit);
    }
    Some(BlastedBv {
        var_count: blaster.next_var - 1,
        clauses: blaster.clauses,
        var_bits,
    })
}

/// Whether a formula holds under `values`. `None` on malformed input.
fn formula_holds(f: &BvFormula, values: &[u128]) -> Option<bool> {
    Some(match f {
        BvFormula::Const(b) => *b,
        BvFormula::Atom(a) => assertion_holds(a, values)?,
        BvFormula::Not(inner) => !formula_holds(inner, values)?,
        BvFormula::And(parts) => {
            let mut all = true;
            for part in parts {
                all &= formula_holds(part, values)?;
            }
            all
        }
        BvFormula::Or(parts) => {
            let mut any = false;
            for part in parts {
                any |= formula_holds(part, values)?;
            }
            any
        }
    })
}

/// Bit-blast a conjunction of assertions into CNF. Returns `None` on malformed
/// input (bad widths, unknown/inconsistent variables). The terms are simplified
/// first (see [`crate::bv_simplify`]), which shrinks the circuits without changing
/// the variables.
pub fn blast_bv(var_count: u32, assertions: &[BvAssertion]) -> Option<BlastedBv> {
    if !crate::bv_simplify::vars_consistent(assertions, var_count) {
        return None;
    }
    let simplified: Vec<BvAssertion> = assertions
        .iter()
        .map(crate::bv_simplify::simplify_assertion)
        .collect();
    blast_bv_unsimplified(var_count, &simplified)
}

/// [`blast_bv`] without simplification. Kept for differential tests and for
/// measuring the effect of the rewrites.
pub fn blast_bv_unsimplified(var_count: u32, assertions: &[BvAssertion]) -> Option<BlastedBv> {
    let mut blaster = Blaster::new();
    let mut var_bits: Vec<Vec<i32>> = vec![Vec::new(); var_count as usize];
    for a in assertions {
        let (lb, rb) = match a {
            BvAssertion::Eq(l, r)
            | BvAssertion::Ult(l, r)
            | BvAssertion::Slt(l, r)
            | BvAssertion::Ule(l, r)
            | BvAssertion::Sle(l, r) => {
                let lb = blaster.term(l, &mut var_bits)?;
                let rb = blaster.term(r, &mut var_bits)?;
                if lb.len() != rb.len() {
                    return None;
                }
                (lb, rb)
            }
        };
        match a {
            BvAssertion::Eq(..) => blaster.blast_eq(&lb, &rb),
            BvAssertion::Ult(..) => blaster.blast_ult(&lb, &rb),
            BvAssertion::Slt(..) => {
                blaster.blast_ult(&Blaster::sign_flipped(&lb), &Blaster::sign_flipped(&rb));
            }
            BvAssertion::Ule(..) => {
                // lb <= rb is the negation of rb < lb.
                let lit = blaster.ult_lit(&rb, &lb);
                blaster.clauses.push(vec![-lit]);
            }
            BvAssertion::Sle(..) => {
                let lit = blaster.ult_lit(&Blaster::sign_flipped(&rb), &Blaster::sign_flipped(&lb));
                blaster.clauses.push(vec![-lit]);
            }
        }
    }
    Some(BlastedBv {
        var_count: blaster.next_var - 1,
        clauses: blaster.clauses,
        var_bits,
    })
}

/// A word-level model: `values[id]` is the value of variable `id`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BvModel {
    /// Word value per variable id.
    pub values: Vec<u128>,
}

/// Evidence shipped with an UNSAT claim: the blasted CNF plus the CDCL proof
/// over it. The kernel re-validates the proof against these clauses; the
/// encoding itself is covered by the differential brute-force tests.
#[derive(Clone, Debug)]
pub struct BvUnsatCert {
    /// Number of SAT variables in the blast (needed by the LRAT checker).
    pub var_count: u32,
    /// The bit-blasted clauses.
    pub clauses: Vec<Vec<i32>>,
    /// Learned clauses in derivation order, ending in the empty clause.
    pub proof: Vec<Vec<i32>>,
}

/// The engine's bit-vector answer with its certificate.
#[derive(Clone, Debug)]
pub enum BvOutcome {
    /// Satisfiable, with a word-level model (kernel-recheckable).
    Sat(BvModel),
    /// Unsatisfiable, with the blast + proof (kernel-recheckable).
    Unsat(BvUnsatCert),
}

/// Decide a conjunction of bit-vector assertions by bit-blasting onto CDCL.
///
/// Returns `None` for malformed problems or if the SAT engine's fuel runs out
/// — both surface as "could not decide", never as a guess. On `Sat` the model
/// is self-checked against the original assertions before being returned.
pub fn solve_bv(var_count: u32, assertions: &[BvAssertion], fuel: u64) -> Option<BvOutcome> {
    let blasted = blast_bv(var_count, assertions)?;
    let ans = crate::sat::solve_cnf(blasted.var_count, &blasted.clauses, fuel);
    match ans.result {
        SolveResult::Sat => {
            let bits = ans.model?;
            let mut values = vec![0u128; var_count as usize];
            for (id, wb) in blasted.var_bits.iter().enumerate() {
                let mut v = 0u128;
                for (k, &l) in wb.iter().enumerate() {
                    let assigned = *bits.get((l.unsigned_abs() - 1) as usize)?;
                    let lit_true = if l > 0 { assigned } else { !assigned };
                    if lit_true && k < 128 {
                        v |= 1u128 << k;
                    }
                }
                values[id] = v;
            }
            // Defense in depth: never claim Sat without checking the model
            // ourselves first; the kernel re-checks independently afterwards.
            for a in assertions {
                match assertion_holds(a, &values) {
                    Some(true) => {}
                    _ => return None,
                }
            }
            Some(BvOutcome::Sat(BvModel { values }))
        }
        SolveResult::Unsat => Some(BvOutcome::Unsat(BvUnsatCert {
            var_count: blasted.var_count,
            clauses: blasted.clauses,
            proof: ans.proof,
        })),
        SolveResult::Unknown => None,
    }
}

/// Decides a conjunction of Boolean formulas over bit-vector atoms. Like
/// [`solve_bv`], a SAT model is self-checked, and an UNSAT answer carries the
/// blast and its proof.
pub fn solve_bv_formulas(var_count: u32, formulas: &[BvFormula], fuel: u64) -> Option<BvOutcome> {
    solve_bv_formulas_cancellable(var_count, formulas, fuel, &Cancel::none())
}

/// Like [`solve_bv_formulas`], but the search also stops once `cancel` is
/// requested, and then gives no answer. A caller that has timed out can request
/// cancellation so that the abandoned search stops using CPU, instead of running
/// until its fuel is spent. With `Cancel::none()` this is `solve_bv_formulas`.
pub fn solve_bv_formulas_cancellable(
    var_count: u32,
    formulas: &[BvFormula],
    fuel: u64,
    cancel: &Cancel,
) -> Option<BvOutcome> {
    let blasted = blast_formulas(var_count, formulas)?;
    let ans =
        crate::sat::solve_cnf_worker(blasted.var_count, &blasted.clauses, fuel, 0, cancel.clone());
    match ans.result {
        SolveResult::Sat => {
            let values = model_values(var_count, &blasted.var_bits, &ans.model?)?;
            for f in formulas {
                if !formula_holds(f, &values)? {
                    return None;
                }
            }
            Some(BvOutcome::Sat(BvModel { values }))
        }
        SolveResult::Unsat => Some(BvOutcome::Unsat(BvUnsatCert {
            var_count: blasted.var_count,
            clauses: blasted.clauses,
            proof: ans.proof,
        })),
        SolveResult::Unknown => None,
    }
}

/// The answer of [`IncrementalBv::check`].
#[derive(Clone, Debug)]
pub enum BvIncOutcome {
    /// Satisfiable. The model satisfies every asserted formula and every
    /// assumption, and it is checked before it is returned.
    Sat(BvModel),
    /// Unsatisfiable under the assumptions.
    Unsat {
        /// Indices into the assumption list of the failed assumptions. With the
        /// asserted formulas, they are unsatisfiable.
        failed: Vec<usize>,
        /// A certificate for the asserted formulas with the failed assumptions,
        /// from a one-shot solve, so it can be checked as any other UNSAT answer.
        cert: BvUnsatCert,
    },
}

/// A bit-vector solver with incremental checks (todo.md, Phase 3).
///
/// Formulas asserted at the base level stay for every check. Scopes, opened
/// with [`push_scope`](IncrementalBv::push_scope), hold formulas that are
/// retracted by [`pop_scope`](IncrementalBv::pop_scope), as SMT-LIB `push` and
/// `pop` do. A scope's formulas are guarded by an activation literal, which
/// every check assumes while the scope is open. The bit-blasting and the learnt
/// clauses are shared across all checks.
pub struct IncrementalBv {
    var_count: u32,
    blaster: Blaster,
    var_bits: Vec<Vec<i32>>,
    sat: crate::sat::IncrementalSat,
    /// How many of the blaster's clauses have been given to `sat`.
    synced: usize,
    /// Formulas asserted at the base level.
    permanent: Vec<BvFormula>,
    /// Open scopes, innermost last: the activation literal and the formulas
    /// asserted in the scope.
    scopes: Vec<(i32, Vec<BvFormula>)>,
}

impl IncrementalBv {
    /// An empty problem over `var_count` bit-vector variables, with ids
    /// `0..var_count`.
    #[must_use]
    pub fn new(var_count: u32) -> Self {
        Self {
            var_count,
            blaster: Blaster::new(),
            var_bits: vec![Vec::new(); var_count as usize],
            sat: crate::sat::IncrementalSat::new(1),
            synced: 0,
            permanent: Vec::new(),
            scopes: Vec::new(),
        }
    }

    /// Opens a scope. Formulas asserted until the matching `pop_scope` are
    /// retracted by it.
    pub fn push_scope(&mut self) {
        let selector = self.blaster.fresh();
        self.sync();
        self.scopes.push((selector, Vec::new()));
    }

    /// Closes the innermost scope and retracts its formulas. Returns `false`
    /// when no scope is open.
    pub fn pop_scope(&mut self) -> bool {
        let Some((selector, _)) = self.scopes.pop() else {
            return false;
        };
        // Retiring the selector satisfies every guard clause of the scope for good.
        self.sat.add_clause(&[-selector]);
        true
    }

    /// The number of open scopes.
    #[must_use]
    pub fn scope_depth(&self) -> usize {
        self.scopes.len()
    }

    /// Asserts `formula` in the innermost open scope, or at the base level when
    /// no scope is open. `None` on malformed input, in which case nothing is
    /// asserted.
    pub fn assert_formula(&mut self, formula: BvFormula) -> Option<()> {
        let lit = self.blaster.formula_lit(&formula, &mut self.var_bits)?;
        self.sync();
        match self.scopes.last_mut() {
            Some((selector, asserted)) => {
                self.sat.add_clause(&[-*selector, lit]);
                asserted.push(formula);
            }
            None => {
                self.sat.add_clause(&[lit]);
                self.permanent.push(formula);
            }
        }
        Some(())
    }

    /// Checks the formulas that are in force under `assumptions`, with a budget
    /// of `fuel` SAT steps. `None` when the input is malformed or the budget
    /// runs out.
    pub fn check(&mut self, assumptions: &[BvFormula], fuel: u64) -> Option<BvIncOutcome> {
        let mut lits: Vec<i32> = self.scopes.iter().map(|(sel, _)| *sel).collect();
        let selector_count = lits.len();
        for a in assumptions {
            lits.push(self.blaster.formula_lit(a, &mut self.var_bits)?);
        }
        self.sync();
        let answer = self.sat.solve_assuming(&lits, fuel);
        let in_force: Vec<BvFormula> = self
            .permanent
            .iter()
            .chain(self.scopes.iter().flat_map(|(_, asserted)| asserted))
            .cloned()
            .collect();
        match answer.result {
            SolveResult::Sat => {
                let values = model_values(self.var_count, &self.var_bits, &answer.model?)?;
                for f in in_force.iter().chain(assumptions) {
                    if !formula_holds(f, &values)? {
                        return None;
                    }
                }
                Some(BvIncOutcome::Sat(BvModel { values }))
            }
            SolveResult::Unsat => {
                // Failed selectors need no report: every open scope's formulas
                // are in the core below, so the core covers them.
                let failed: Vec<usize> = answer
                    .failed
                    .iter()
                    .filter_map(|lit| lits.iter().position(|l| l == lit))
                    .filter(|&i| i >= selector_count)
                    .map(|i| i - selector_count)
                    .collect();
                let mut core = in_force;
                core.extend(failed.iter().map(|&i| assumptions[i].clone()));
                match solve_bv_formulas(self.var_count, &core, fuel)? {
                    BvOutcome::Unsat(cert) => Some(BvIncOutcome::Unsat { failed, cert }),
                    BvOutcome::Sat(_) => None,
                }
            }
            SolveResult::Unknown => None,
        }
    }

    /// Gives the SAT solver the variables and clauses the blaster has made since
    /// the last call.
    fn sync(&mut self) {
        self.sat.ensure_vars(self.blaster.next_var - 1);
        for clause in &self.blaster.clauses[self.synced..] {
            self.sat.add_clause(clause);
        }
        self.synced = self.blaster.clauses.len();
    }
}

/// Reads each variable's word value from a SAT model.
fn model_values(var_count: u32, var_bits: &[Vec<i32>], bits: &[bool]) -> Option<Vec<u128>> {
    let mut values = vec![0u128; var_count as usize];
    for (id, wb) in var_bits.iter().enumerate() {
        let mut v = 0u128;
        for (k, &l) in wb.iter().enumerate() {
            let assigned = *bits.get((l.unsigned_abs() - 1) as usize)?;
            let lit_true = if l > 0 { assigned } else { !assigned };
            if lit_true && k < 128 {
                v |= 1u128 << k;
            }
        }
        values[id] = v;
    }
    Some(values)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic)]
mod tests {
    use super::*;

    fn v(id: u32, w: u8) -> BvTerm {
        BvTerm::var(id, w).unwrap()
    }
    fn k(w: u8, val: u128) -> BvTerm {
        BvTerm::constant(w, val).unwrap()
    }
    fn eq(l: BvTerm, r: BvTerm) -> BvAssertion {
        BvAssertion::eq(l, r).unwrap()
    }

    #[test]
    fn a_search_cancelled_before_it_starts_gives_no_answer() {
        // x * y == -5 (mod 2^32) needs a search, so the cancellation is seen.
        let product = BvTerm::mul(v(0, 32), v(1, 32)).unwrap();
        let formulas = vec![BvFormula::Atom(eq(product, k(32, 0xFFFF_FFFB)))];
        let cancel = Cancel::shared();
        cancel.request();
        assert!(solve_bv_formulas_cancellable(2, &formulas, 10_000_000, &cancel).is_none());
        // Without the request the same problem is decided.
        assert!(matches!(
            solve_bv_formulas(2, &formulas, 10_000_000),
            Some(BvOutcome::Sat(_))
        ));
    }

    #[test]
    fn bv_self_xor_equation_is_sat() {
        // (x0^x0) & (x0+x0) == (x0|x0) ^ (x0^x0) reduces to 0 == x0, so
        // x0 = 0 satisfies it. This is the formula that exposed a second CDCL
        // `analyze()` bug beyond the satisfied-literal one above: `propagate`
        // does not guarantee the propagated literal sits at index 0 of its
        // reason clause (a watch swap can leave it at index 1), so skipping
        // index 0 on non-initial resolution steps silently dropped a real
        // antecedent literal, corrupting the derivation into a bogus learnt
        // unit clause and a false `Unsat`.
        let x0 = v(0, 3);
        let lhs = BvTerm::and(
            BvTerm::xor(x0.clone(), x0.clone()).unwrap(),
            BvTerm::add(x0.clone(), x0.clone()).unwrap(),
        )
        .unwrap();
        let rhs = BvTerm::xor(
            BvTerm::or(x0.clone(), x0.clone()).unwrap(),
            BvTerm::xor(x0.clone(), x0.clone()).unwrap(),
        )
        .unwrap();
        let asserts = vec![eq(lhs, rhs)];
        match solve_bv(1, &asserts, 10_000_000) {
            Some(BvOutcome::Sat(m)) => assert_eq!(m.values[0], 0),
            other => panic!("engine should find x0=0 satisfiable, got {:?}", other),
        }
    }

    #[test]
    fn wide_128_bit_wrapping_is_exact() {
        // x + 1 == 0 at 128 bits forces x = 2^128 - 1. A 64-bit mask would
        // make the constant 1 wrap at the wrong place.
        let x = v(0, 128);
        let asserts = vec![eq(BvTerm::add(x, k(128, 1)).unwrap(), k(128, 0))];
        match solve_bv(1, &asserts, 10_000_000) {
            Some(BvOutcome::Sat(m)) => assert_eq!(m.values[0], u128::MAX),
            other => panic!("x + 1 == 0 at 128 bits should be SAT, got {:?}", other),
        }
    }

    #[test]
    fn blast_bv_agrees_with_semantics() {
        // Trusted oracle: random QF_BV assertions must be equisatisfiable between
        // the semantic evaluator (`eval_bv`) and the bit-blast encoder. A mismatch
        // means the encoder over-/under-constrains. Catches blast soundness bugs.
        struct Lcg(u128);
        impl Lcg {
            fn next(&mut self) -> u128 {
                self.0 = self
                    .0
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                self.0
            }
            fn below(&mut self, n: u128) -> u128 {
                self.next() % n
            }
        }
        let mut rng = Lcg(0x9e3779b9);
        fn gen_term(rng: &mut Lcg, vars: u32, depth: u32) -> BvTerm {
            if depth == 0 || rng.below(3) == 0 {
                return BvTerm::var(rng.below(vars as u128) as u32, 3).unwrap();
            }
            let a = gen_term(rng, vars, depth - 1);
            let b = gen_term(rng, vars, depth - 1);
            match rng.below(7) {
                0 => BvTerm::and(a, b).unwrap(),
                1 => BvTerm::or(a, b).unwrap(),
                2 => BvTerm::xor(a, b).unwrap(),
                3 => BvTerm::add(a, b).unwrap(),
                4 => BvTerm::sub(a, b).unwrap(),
                5 => BvTerm::not(a).unwrap(),
                _ => BvTerm::neg(a).unwrap(),
            }
        }
        for _ in 0..5000u32 {
            let vars = 1 + rng.below(3) as u32; // 1..3 vars
            let t1 = gen_term(&mut rng, vars, 2);
            let t2 = gen_term(&mut rng, vars, 2);
            let asserts = vec![eq(t1.clone(), t2.clone())];
            // Semantic satisfiability via exhaustive enumeration.
            let mut semantic = false;
            let total = 1u128 << (3 * vars);
            let mut assign = 0u128;
            while assign < total {
                let mut vals: Vec<u128> = Vec::with_capacity(vars as usize);
                for vi in 0..vars {
                    vals.push((assign >> (3 * vi)) & 0b111);
                }
                if assertion_holds(&asserts[0], &vals) == Some(true) {
                    semantic = true;
                    break;
                }
                assign += 1;
            }
            match solve_bv(vars, &asserts, 10_000_000) {
                Some(BvOutcome::Sat(_)) => {
                    assert!(
                        semantic,
                        "blast SAT but semantics UNSAT: {:?} == {:?}",
                        t1, t2
                    );
                }
                Some(BvOutcome::Unsat(_)) => {
                    assert!(
                        !semantic,
                        "blast UNSAT but semantics SAT: {:?} == {:?}",
                        t1, t2
                    );
                }
                None => panic!("engine gave up (bug) on {:?} == {:?}", t1, t2),
            }
        }
    }

    #[test]
    fn bv_ult_with_absorbing_rhs_is_unsat() {
        // x1 <u (x0|x1) & (x1&x0): RHS == x0&x1 <= x1 always, so the assertion
        // x1 <u (x0&x1) is impossible => UNSAT. This is the formula that exposed
        // the analyse() bug where satisfied literals were marked `seen`, sending
        // the search into an empty-learnt bail and burning all fuel (Unknown).
        let x0 = v(0, 3);
        let x1 = v(1, 3);
        let or_t = BvTerm::or(x0.clone(), x1.clone()).unwrap();
        let and_t = BvTerm::and(x1.clone(), x0.clone()).unwrap();
        let rhs = BvTerm::and(or_t, and_t).unwrap();
        let asserts = vec![BvAssertion::ult(x1.clone(), rhs).unwrap()];

        // Brute-force ground truth (3-bit variables => 8*8 cases).
        let mut satisfiable = false;
        for a in 0..8u128 {
            for b in 0..8u128 {
                if let Some(true) = assertion_holds(&asserts[0], &[a, b]) {
                    satisfiable = true;
                }
            }
        }
        assert!(!satisfiable, "precondition: formula must be UNSAT");

        match solve_bv(2, &asserts, 10_000_000) {
            Some(BvOutcome::Unsat(_)) => {}
            other => panic!("engine should prove UNSAT, got {:?}", other),
        }
    }

    #[test]
    fn constructor_width_validation() {
        assert!(BvTerm::var(0, 0).is_none());
        assert!(BvTerm::var(0, 128).is_some());
        assert!(BvTerm::var(0, 129).is_none());
        assert!(BvTerm::concat(v(0, 100), v(1, 40)).is_none()); // 140 > 128
        assert!(BvTerm::concat(v(0, 64), v(1, 64)).is_some()); // exactly 128
        let t = v(0, 8);
        assert!(BvTerm::extract(t.clone(), 8, 0).is_none()); // hi >= width
        assert!(BvTerm::extract(t.clone(), 6, 7).is_none()); // lo > hi
        assert!(BvTerm::and(v(0, 8), v(1, 9)).is_none()); // width mismatch
                                                          // Constants are masked on construction.
        assert_eq!(k(4, 0xFF), k(4, 0xF));
        assert_eq!(t.width(), 8);
        assert_eq!(BvTerm::concat(v(0, 5), v(1, 3)).unwrap().width(), 8);
        assert_eq!(BvTerm::extract(v(0, 8), 6, 2).unwrap().width(), 5);
    }

    #[test]
    fn eval_matches_word_semantics() {
        // add wraps: (12 + 5) mod 16 = 1 at width 4.
        let t = BvTerm::add(k(4, 12), k(4, 5)).unwrap();
        assert_eq!(eval_bv(&t, &[]), Some(1));
        // sub wraps below zero.
        let t = BvTerm::sub(k(4, 3), k(4, 7)).unwrap();
        assert_eq!(eval_bv(&t, &[]), Some(12));
        // neg of 0 is 0; not flips within the width.
        assert_eq!(eval_bv(&BvTerm::neg(k(4, 0)).unwrap(), &[]), Some(0));
        assert_eq!(eval_bv(&BvTerm::not(k(4, 0)).unwrap(), &[]), Some(15));
        // Shifts: overshoot yields zero.
        let x = v(0, 8);
        let env = [0b1010_1100u128];
        assert_eq!(
            eval_bv(&BvTerm::shl(x.clone(), 2).unwrap(), &env),
            Some(0b1011_0000)
        );
        assert_eq!(
            eval_bv(&BvTerm::lshr(x.clone(), 2).unwrap(), &env),
            Some(0b0010_1011)
        );
        assert_eq!(eval_bv(&BvTerm::lshr(x.clone(), 8).unwrap(), &env), Some(0));
        // Concat puts `lo` in the low bits.
        let c = BvTerm::concat(v(0, 4), v(1, 4)).unwrap();
        assert_eq!(eval_bv(&c, &[0xD, 0x7]), Some(0xD7));
        // Extract pulls bits lo..=hi.
        let e = BvTerm::extract(v(0, 8), 5, 2).unwrap();
        assert_eq!(eval_bv(&e, &[0b1010_1100]), Some(0b1011));
        // Out-of-range variable id is None, never a panic.
        assert_eq!(eval_bv(&v(9, 4), &[]), None);
    }

    #[test]
    fn unsat_xor_self_complement() {
        // x ^ ~x == 1111 always, so equating it to 0 is unsatisfiable.
        let w = 4;
        let x = v(0, w);
        let taut = BvTerm::xor(x.clone(), BvTerm::not(x).unwrap()).unwrap();
        let asserts = vec![eq(taut, k(w, 0))];
        match solve_bv(1, &asserts, 1_000_000) {
            Some(BvOutcome::Unsat(_)) => {}
            other => panic!("expected Unsat, got {:?}", other.is_some()),
        }
    }

    #[test]
    fn sat_add_one_wraps_to_zero() {
        // x + 1 == 0 at width 4 forces x = 15 (wrapping).
        let w = 4;
        let t = BvTerm::add(v(0, w), k(w, 1)).unwrap();
        let asserts = vec![eq(t, k(w, 0))];
        match solve_bv(1, &asserts, 1_000_000) {
            Some(BvOutcome::Sat(model)) => {
                assert_eq!(model.values, vec![15]);
                // The kernel-side re-check would substitute and agree.
                assert!(assertion_holds(&asserts[0], &model.values) == Some(true));
            }
            _ => panic!("expected Sat"),
        }
    }

    #[test]
    fn ult_conflict_is_unsat() {
        // x < 3 and x == 5 cannot both hold.
        let asserts = vec![
            BvAssertion::ult(v(0, 8), k(8, 3)).unwrap(),
            eq(v(0, 8), k(8, 5)),
        ];
        assert!(matches!(
            solve_bv(1, &asserts, 1_000_000),
            Some(BvOutcome::Unsat(_))
        ));
    }

    #[test]
    fn concat_extract_roundtrip_sat() {
        // Concat(hi=x, lo=y) == 0xAB and Extract(bits 7..=4) == 0xA jointly SAT.
        let w = 4;
        let cat = BvTerm::concat(v(0, w), v(1, w)).unwrap();
        let ext = BvTerm::extract(cat.clone(), 7, 4).unwrap();
        let asserts = vec![eq(cat, k(8, 0xAB)), eq(ext, k(4, 0xA))];
        match solve_bv(2, &asserts, 1_000_000) {
            Some(BvOutcome::Sat(model)) => {
                let (x, y) = (model.values[0], model.values[1]);
                assert_eq!((x << 4) | y, 0xAB);
            }
            _ => panic!("expected Sat"),
        }
    }

    #[test]
    fn malformed_problems_yield_none() {
        // A width mismatch between assertion sides (built directly, bypassing
        // the validating constructors) is rejected by the blaster.
        let bad = [BvAssertion::Eq(v(0, 4), k(8, 1))];
        assert!(blast_bv(1, &bad).is_none());
        assert!(solve_bv(1, &bad, 1_000).is_none());
        // An unknown variable id is rejected, not indexed out of bounds.
        let asserts = vec![eq(v(5, 4), k(4, 1))];
        assert!(solve_bv(1, &asserts, 1_000).is_none());
        // An inconsistent width for the same id across terms is rejected.
        let mixed = [BvAssertion::Eq(
            BvTerm::concat(v(0, 2), v(0, 2)).unwrap(),
            v(0, 4),
        )];
        assert!(blast_bv(1, &mixed).is_none());
    }
}

/// Differential brute-force oracle: on small random problems the engine's
/// verdict must agree with ground truth in *both* directions. This is what
/// closes the encoder trust gap documented at the top of this file: a circuit
/// bug that over-constrains shows up as a bogus `Unsat` here; one that
/// under-constrains lets `Sat` through where brute force says UNSAT.
#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod oracle {
    use super::*;
    use proptest::prelude::*;

    fn w() -> impl Strategy<Value = u8> {
        1u8..=3
    }
    fn konst() -> impl Strategy<Value = u128> {
        0u128..8
    }
    fn decode_op(i: u8) -> BvBinOp {
        match i {
            0 => BvBinOp::And,
            1 => BvBinOp::Or,
            2 => BvBinOp::Xor,
            3 => BvBinOp::Add,
            _ => BvBinOp::Sub,
        }
    }

    // `(t1 op t2) == c` plus an optional second var, brute-forced end to end.
    proptest! {
        #[test]
        fn engine_agrees_with_brute_force(
            width in w(),
            k1 in konst(), k2 in konst(),
            raw_op1 in 0u8..5, raw_op2 in 0u8..5,
            use_second_var in proptest::bool::ANY,
            assert_ult_too in proptest::bool::ANY,
            ult_bound in konst(),
        ) {
            let op1 = decode_op(raw_op1);
            let op2 = decode_op(raw_op2);
            let m = mask(width);
            let x = BvTerm::var(0, width).unwrap();
            let inner = BvTerm::BinOp { op: op1, lhs: Box::new(x.clone()), rhs: Box::new(BvTerm::constant(width, k1 & m).unwrap()) };
            let t1 = if use_second_var {
                let y = BvTerm::var(1, width).unwrap();
                BvTerm::BinOp { op: op2, lhs: Box::new(inner), rhs: Box::new(y) }
            } else {
                inner
            };
            let mut asserts = vec![BvAssertion::Eq(t1.clone(), BvTerm::constant(width, k2 & m).unwrap())];
            if assert_ult_too {
                let t2 = if use_second_var {
                    BvTerm::var(1, width).unwrap()
                } else {
                    x
                };
                asserts.push(BvAssertion::Ult(t2, BvTerm::constant(width, ult_bound & m).unwrap()));
            }

            // Ground truth by enumeration.
            let domain = 1u128 << width;
            let mut truth_sat = false;
            'outer: for vx in 0..domain {
                for vy in 0..domain {
                    let values = if use_second_var { vec![vx, vy] } else { vec![vx] };
                    let mut all = true;
                    for a in &asserts {
                        match assertion_holds(a, &values) {
                            Some(true) => {}
                            _ => { all = false; break; }
                        }
                    }
                    if all { truth_sat = true; break 'outer; }
                }
            }

            match solve_bv(if use_second_var { 2 } else { 1 }, &asserts, 10_000_000) {
                Some(BvOutcome::Sat(model)) => {
                    prop_assert!(truth_sat, "engine said Sat but brute force says UNSAT");
                    for a in &asserts {
                        prop_assert_eq!(assertion_holds(a, &model.values), Some(true));
                    }
                }
                Some(BvOutcome::Unsat(_)) => {
                    prop_assert!(!truth_sat, "engine said Unsat but brute force found a model");
                    // Proof revalidation against the blast happens in the
                    // periphery's `solve_and_check_bv` tests (the checker
                    // crate sits above this one).
                }
                None => { /* fuel/malformed: skip */ }
            }
        }
    }

    // `solve_bv` turns a model that fails its self-check into `None`, which the
    // differential lanes count as "undecided" and skip. This test looks at the raw
    // SAT model before that step, so a wrong model fails here instead of being hidden.
    proptest! {
        #[test]
        fn raw_sat_model_passes_self_check(
            width in w(),
            k1 in konst(), k2 in konst(),
            raw_op1 in 0u8..5,
            use_second_var in proptest::bool::ANY,
        ) {
            let op1 = decode_op(raw_op1);
            let m = mask(width);
            let x = BvTerm::var(0, width).unwrap();
            let inner = BvTerm::BinOp { op: op1, lhs: Box::new(x), rhs: Box::new(BvTerm::constant(width, k1 & m).unwrap()) };
            let t1 = if use_second_var {
                let y = BvTerm::var(1, width).unwrap();
                BvTerm::BinOp { op: BvBinOp::Xor, lhs: Box::new(inner), rhs: Box::new(y) }
            } else {
                inner
            };
            let asserts = [BvAssertion::Eq(t1, BvTerm::constant(width, k2 & m).unwrap())];
            let nvars = if use_second_var { 2 } else { 1 };
            let Some(blasted) = blast_bv(nvars, &asserts) else {
                return Ok(());
            };
            let ans = crate::sat::solve_cnf(blasted.var_count, &blasted.clauses, 10_000_000);
            if ans.result == SolveResult::Sat {
                let bits = ans.model.ok_or_else(|| proptest::test_runner::TestCaseError::fail("Sat without a model"))?;
                let mut values = vec![0u128; nvars as usize];
                for (id, wb) in blasted.var_bits.iter().enumerate() {
                    let mut v = 0u128;
                    for (k, &l) in wb.iter().enumerate() {
                        let assigned = bits[(l.unsigned_abs() - 1) as usize];
                        let lit_true = if l > 0 { assigned } else { !assigned };
                        if lit_true && k < 128 {
                            v |= 1u128 << k;
                        }
                    }
                    values[id] = v;
                }
                for a in &asserts {
                    prop_assert_eq!(
                        assertion_holds(a, &values),
                        Some(true),
                        "raw SAT model fails the self-check (values {:?})",
                        values
                    );
                }
            }
        }
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic)]
mod formula_tests {
    use super::*;

    fn v(id: u32, w: u8) -> BvTerm {
        BvTerm::var(id, w).unwrap()
    }

    fn k(w: u8, value: u128) -> BvTerm {
        BvTerm::constant(w, value).unwrap()
    }

    fn eq_atom(l: BvTerm, r: BvTerm) -> BvFormula {
        BvFormula::Atom(BvAssertion::eq(l, r).unwrap())
    }

    fn ult_atom(l: BvTerm, r: BvTerm) -> BvFormula {
        BvFormula::Atom(BvAssertion::ult(l, r).unwrap())
    }

    #[test]
    fn disjunction_forces_a_model_value() {
        // (x == 2 or x == 3) and x < 3 forces x == 2.
        let x = v(0, 2);
        let formulas = vec![
            BvFormula::Or(vec![
                eq_atom(x.clone(), k(2, 2)),
                eq_atom(x.clone(), k(2, 3)),
            ]),
            ult_atom(x, k(2, 3)),
        ];
        match solve_bv_formulas(1, &formulas, 10_000_000) {
            Some(BvOutcome::Sat(m)) => assert_eq!(m.values[0], 2),
            other => panic!("expected SAT with x == 2, got {other:?}"),
        }
    }

    #[test]
    fn excluding_every_value_is_unsat() {
        // x is 0 or 1, and not 0, and not 1: UNSAT, with a certificate.
        let x = v(0, 1);
        let formulas = vec![
            BvFormula::Or(vec![
                eq_atom(x.clone(), k(1, 0)),
                eq_atom(x.clone(), k(1, 1)),
            ]),
            BvFormula::Not(Box::new(eq_atom(x.clone(), k(1, 0)))),
            BvFormula::Not(Box::new(eq_atom(x, k(1, 1)))),
        ];
        assert!(matches!(
            solve_bv_formulas(1, &formulas, 10_000_000),
            Some(BvOutcome::Unsat(_))
        ));
    }

    /// Random small formulas over two 2-bit variables agree with brute force:
    /// SAT exactly when some assignment satisfies them, and a SAT model
    /// satisfies every formula.
    #[test]
    fn formulas_agree_with_brute_force() {
        struct Lcg(u64);
        impl Lcg {
            fn below(&mut self, n: u64) -> u64 {
                self.0 = self
                    .0
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                (self.0 >> 33) % n
            }
        }
        fn term(rng: &mut Lcg) -> BvTerm {
            match rng.below(4) {
                0 => v(0, 2),
                1 => v(1, 2),
                2 => k(2, u128::from(rng.below(4))),
                _ => BvTerm::add(v(0, 2), k(2, u128::from(rng.below(4)))).unwrap(),
            }
        }
        fn formula(rng: &mut Lcg, depth: u32) -> BvFormula {
            if depth == 0 || rng.below(3) == 0 {
                let (l, r) = (term(rng), term(rng));
                return if rng.below(2) == 0 {
                    eq_atom(l, r)
                } else {
                    ult_atom(l, r)
                };
            }
            match rng.below(3) {
                0 => BvFormula::Not(Box::new(formula(rng, depth - 1))),
                1 => BvFormula::And(vec![formula(rng, depth - 1), formula(rng, depth - 1)]),
                _ => BvFormula::Or(vec![formula(rng, depth - 1), formula(rng, depth - 1)]),
            }
        }
        let mut rng = Lcg(0x5eed);
        for _ in 0..200 {
            let f = formula(&mut rng, 3);
            let formulas = vec![f.clone()];
            let brute = (0..16u128).any(|code| {
                let values = [code & 3, code >> 2];
                formula_holds(&f, &values) == Some(true)
            });
            match solve_bv_formulas(2, &formulas, 10_000_000) {
                Some(BvOutcome::Sat(m)) => {
                    assert!(brute, "solver says SAT, brute force says UNSAT: {f:?}");
                    assert_eq!(formula_holds(&f, &m.values), Some(true));
                }
                Some(BvOutcome::Unsat(_)) => {
                    assert!(
                        !brute,
                        "solver says UNSAT, brute force found a model: {f:?}"
                    );
                }
                None => panic!("solver gave no answer for {f:?}"),
            }
        }
    }

    #[test]
    fn multiplication_by_an_odd_constant_has_one_solution() {
        // 3 * x == 6 (mod 8) has the unique solution x == 2.
        let x = v(0, 3);
        let formulas = vec![eq_atom(BvTerm::mul(k(3, 3), x).unwrap(), k(3, 6))];
        match solve_bv_formulas(1, &formulas, 10_000_000) {
            Some(BvOutcome::Sat(m)) => assert_eq!(m.values[0], 2),
            other => panic!("expected x == 2, got {other:?}"),
        }
    }

    #[test]
    fn multiplication_by_two_is_never_odd() {
        // 2 * x == 1 (mod 8) has no solution.
        let x = v(0, 3);
        let formulas = vec![eq_atom(BvTerm::mul(k(3, 2), x).unwrap(), k(3, 1))];
        assert!(matches!(
            solve_bv_formulas(1, &formulas, 10_000_000),
            Some(BvOutcome::Unsat(_))
        ));
    }

    #[test]
    fn multiplication_agrees_with_brute_force_on_every_target() {
        for target in 0..8u128 {
            let f = eq_atom(BvTerm::mul(v(0, 3), v(1, 3)).unwrap(), k(3, target));
            let brute = (0..8u128).any(|a| (0..8u128).any(|b| (a * b) % 8 == target));
            match solve_bv_formulas(2, &[f.clone()], 10_000_000) {
                Some(BvOutcome::Sat(m)) => {
                    assert!(brute, "target {target}: solver SAT, brute UNSAT");
                    assert_eq!(formula_holds(&f, &m.values), Some(true));
                }
                Some(BvOutcome::Unsat(_)) => {
                    assert!(!brute, "target {target}: solver UNSAT, brute found a model");
                }
                None => panic!("no answer for target {target}"),
            }
        }
    }
}
