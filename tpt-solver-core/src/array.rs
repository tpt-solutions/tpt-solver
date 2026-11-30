//! QF_AX array theory — ground arrays with positive equalities (Phase 5).
//!
//! Fragment: conjunctions of *equalities* and *disequalities* between element
//! terms ([`ElemExpr`]: variables, constants, `select`) and array terms
//! ([`ArrayExpr`]: array variables, constant arrays, `store`). Disequalities never
//! feed the partition. An UNSAT either forces two distinct constants equal, or merges
//! the two sides of an asserted disequality, and the certificate says which
//! ([`AxCertificate::clash`]).
//!
//! Decision procedure: congruence closure modulo the select-over-store axioms,
//! fuel-bounded:
//!
//! * `select(store(a, i, v), i) ≡ v` (same index),
//! * `select(store(a, i, v), j) ≡ select(a, j)` when `i, j` are distinct
//!   representatives (a *walk* through the store),
//! * `select(constarray(v), j) ≡ v`,
//! * congruence: equal arrays read at equal indices give equal elements.
//!
//! Certificate story:
//!
//! * **UNSAT** — [`AxCertificate`] lists the axiom instances used, each a term
//!   with purely *local*, syntactically checkable shape (`select` over a
//!   literal `store`, etc.) plus a precondition decidable by the checker's own
//!   union-find at application time. The kernel never sees engine internals.
//!   Constants can only enter a class through the input assertions or through
//!   a store/constant-array operand (both part of the anchored term shape), so
//!   fabricated facts cannot manufacture a clash. The engine additionally
//!   replays every certificate with a naive mirror of the kernel's rules and
//!   refuses to claim `Unsat` unless the replay reproduces the clash.
//! * **SAT** — a concrete [`ArrayModel`] (per-array default + sorted finite
//!   entries). The engine self-evaluates all assertions before claiming
//!   success; the kernel re-evaluates independently
//!   (`tpt_solver_check::array::check_array_model`).
//!
//! All traversals are iterative and everything is fuel-bounded; malformed
//! input yields `None` ("could not decide"), never a panic.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

/// An element-sorted term: variables/constants, or a selection out of an
/// array.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ElemExpr {
    /// An element variable (dense id `0..evar_count`).
    Var(u32),
    /// A concrete element.
    Const(u64),
    /// `Select(arr, idx)` — read the array at an index.
    Select(Box<ArrayExpr>, Box<ElemExpr>),
}

/// An array-sorted term.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ArrayExpr {
    /// An array variable (dense id `0..avar_count`).
    AVar(u32),
    /// The array constantly equal to `v` at every index.
    ConstArray(Box<ElemExpr>),
    /// `Store(arr, idx, val)` — functional update.
    Store(Box<ArrayExpr>, Box<ElemExpr>, Box<ElemExpr>),
}

/// An assertion of the array problem.
///
/// Equalities and disequalities between element terms and between array terms.
/// Arrays range over an unbounded index universe, so two arrays are distinct
/// exactly when they differ at some index (extensionality).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArrAssertion {
    /// Two element terms are equal.
    ElemsEqual(ElemExpr, ElemExpr),
    /// Two array terms are equal.
    ArraysEqual(ArrayExpr, ArrayExpr),
    /// Two element terms are different.
    ElemsDistinct(ElemExpr, ElemExpr),
    /// Two array terms are different (differ at some index).
    ArraysDistinct(ArrayExpr, ArrayExpr),
}

impl ElemExpr {
    /// Element variable.
    pub fn var(id: u32) -> ElemExpr {
        ElemExpr::Var(id)
    }
    /// Element constant.
    pub fn konst(v: u64) -> ElemExpr {
        ElemExpr::Const(v)
    }
    /// Selection term.
    pub fn select(arr: ArrayExpr, idx: ElemExpr) -> ElemExpr {
        ElemExpr::Select(Box::new(arr), Box::new(idx))
    }
}

impl ArrayExpr {
    /// Array variable.
    pub fn avar(id: u32) -> ArrayExpr {
        ArrayExpr::AVar(id)
    }
    /// Constant array.
    pub fn const_array(v: ElemExpr) -> ArrayExpr {
        ArrayExpr::ConstArray(Box::new(v))
    }
    /// Functional update term.
    pub fn store(arr: ArrayExpr, idx: ElemExpr, val: ElemExpr) -> ArrayExpr {
        ArrayExpr::Store(Box::new(arr), Box::new(idx), Box::new(val))
    }
}

/// A concrete array: a default value plus finitely many overriding entries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConcreteArray {
    /// Value at indices without an entry.
    pub default: u64,
    /// Overriding `(index, value)` pairs, sorted strictly ascending by index.
    pub entries: Vec<(u64, u64)>,
}

impl ConcreteArray {
    /// The constant array `v`.
    pub fn constant(v: u64) -> ConcreteArray {
        ConcreteArray {
            default: v,
            entries: Vec::new(),
        }
    }

    /// Read at an index (binary search over the entries).
    pub fn read(&self, idx: u64) -> u64 {
        match self.entries.binary_search_by_key(&idx, |&(i, _)| i) {
            Ok(pos) => self.entries[pos].1,
            Err(_) => self.default,
        }
    }

    /// Functional update: this array written at `idx`.
    pub fn written(&self, idx: u64, val: u64) -> ConcreteArray {
        let mut out = self.clone();
        match out.entries.binary_search_by_key(&idx, |&(i, _)| i) {
            Ok(pos) => out.entries[pos].1 = val,
            Err(pos) => out.entries.insert(pos, (idx, val)),
        }
        out
    }

    /// Whether two arrays denote the same function on the whole index universe.
    ///
    /// Structural `==` is not enough: an entry that repeats the default value
    /// changes the entry list without changing the content. Entries equal to the
    /// default are dropped before comparing.
    pub fn same_content(&self, other: &ConcreteArray) -> bool {
        self.default == other.default
            && self
                .entries
                .iter()
                .filter(|(_, v)| *v != self.default)
                .eq(other.entries.iter().filter(|(_, v)| *v != other.default))
    }
}

/// A claimed model: one concrete array per array variable, one value per
/// element variable (both indexed by dense id).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ArrayModel {
    /// Content per array variable id.
    pub arrays: Vec<ConcreteArray>,
    /// Value per element variable id.
    pub elems: Vec<u64>,
}

/// Maximum expression depth accepted by evaluation/interning; deeper
/// adversarial inputs degrade to `None` instead of overflowing the stack.
const MAX_DEPTH: u32 = 2048;

/// Evaluate an element term under a model. `None` if a variable id falls
/// outside the model or the term is pathologically deep.
pub fn eval_elem(e: &ElemExpr, m: &ArrayModel) -> Option<u64> {
    fn go(e: &ElemExpr, m: &ArrayModel, d: u32) -> Option<u64> {
        if d > MAX_DEPTH {
            return None;
        }
        match e {
            ElemExpr::Var(id) => m.elems.get(*id as usize).copied(),
            ElemExpr::Const(v) => Some(*v),
            ElemExpr::Select(arr, idx) => {
                let a = eval_array_go(arr, m, d + 1)?;
                let i = go(idx, m, d + 1)?;
                Some(a.read(i))
            }
        }
    }
    go(e, m, 0)
}

/// Evaluate an array term under a model into its concrete content.
pub fn eval_array(a: &ArrayExpr, m: &ArrayModel) -> Option<ConcreteArray> {
    eval_array_go(a, m, 0)
}

fn eval_array_go(a: &ArrayExpr, m: &ArrayModel, d: u32) -> Option<ConcreteArray> {
    if d > MAX_DEPTH {
        return None;
    }
    match a {
        ArrayExpr::AVar(id) => m.arrays.get(*id as usize).cloned(),
        ArrayExpr::ConstArray(v) => Some(ConcreteArray::constant(eval_elem(v, m)?)),
        ArrayExpr::Store(base, idx, val) => {
            let b = eval_array_go(base, m, d + 1)?;
            let i = eval_elem(idx, m)?;
            let v = eval_elem(val, m)?;
            Some(b.written(i, v))
        }
    }
}

/// Do all assertions hold under `model`? `None` on malformed/short models.
pub fn assertions_hold(assertions: &[ArrAssertion], model: &ArrayModel) -> Option<bool> {
    for a in assertions {
        let ok = match a {
            ArrAssertion::ElemsEqual(l, r) => eval_elem(l, model)? == eval_elem(r, model)?,
            ArrAssertion::ArraysEqual(l, r) => {
                eval_array(l, model)?.same_content(&eval_array(r, model)?)
            }
            ArrAssertion::ElemsDistinct(l, r) => eval_elem(l, model)? != eval_elem(r, model)?,
            ArrAssertion::ArraysDistinct(l, r) => {
                !eval_array(l, model)?.same_content(&eval_array(r, model)?)
            }
        };
        if !ok {
            return Some(false);
        }
    }
    Some(true)
}

// ---------------------------------------------------------------------------
// Certificate types
// ---------------------------------------------------------------------------

/// One axiom instance used in an UNSAT derivation. Every variant carries only
/// terms with *local* syntactic shape, so a checker can validate each instance
/// without any engine internals: constants can enter a class only through the
/// input assertions or through a `store`/`constarray` operand that is part of
/// the checked shape itself.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AxFact {
    /// `select(store(a, i, v), j)` with `i ≡ j` at application time yields `v`.
    SelectOfStoreIsIndex {
        /// The whole `select` term (its array argument must be a literal
        /// `store`).
        select: ElemExpr,
    },
    /// `select(store(a, i, v), j)` with `i ≢ j` at application time equals
    /// `inner`, which must be literally `select(a, j)` (the store walked
    /// through).
    SelectOfStoreWalk {
        /// The whole `select` term.
        select: ElemExpr,
        /// The walked-through `select(a, j)` term.
        inner: ElemExpr,
    },
    /// `select(constarray(v), j)` equals `v`, unconditionally.
    SelectOfConstArray {
        /// The whole `select` term (array argument must be a literal
        /// `constarray`).
        select: ElemExpr,
    },
    /// Two `select`s whose array arguments are united and whose indices are
    /// united are themselves equal.
    CongruentSelects {
        /// Left `select` term.
        left: ElemExpr,
        /// Right `select` term.
        right: ElemExpr,
    },
    /// Skolem extensionality. For an asserted `ArraysDistinct(left, right)`, the
    /// element variable `index` (fresh: no input assertion mentions it) witnesses
    /// `select(left, index) != select(right, index)`. Any model of the input
    /// extends with such a witness, so this extra disequality is sound. Only valid
    /// at the top level of a certificate.
    Extensionality {
        /// Left array of the asserted array disequality.
        left: ArrayExpr,
        /// Right array of the asserted array disequality.
        right: ArrayExpr,
        /// The fresh element variable, `ElemExpr::Var`.
        index: ElemExpr,
    },
    /// A case split on whether `i = j`. The problem is UNSAT if it is UNSAT with
    /// `i = j` added (`equal`) and UNSAT with `i != j` added (`distinct`). Only
    /// valid as the single top-level fact of a certificate, and its branches may
    /// not split again.
    SplitOnEquality {
        /// Left index term.
        i: ElemExpr,
        /// Right index term.
        j: ElemExpr,
        /// Refutation of the problem with `i = j` added.
        equal: AxCertificate,
        /// Refutation of the problem with `i != j` added.
        distinct: AxCertificate,
    },
}

/// The disequality that the derivation contradicts: its two sides end up in one
/// class. Carried by value so the checker can match it against the input
/// assertions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Disequality {
    /// An element disequality `l != r`.
    Elems(ElemExpr, ElemExpr),
    /// An array disequality `l != r`.
    Arrays(ArrayExpr, ArrayExpr),
}

/// UNSAT evidence: the axiom instances used by the closure, and optionally the
/// asserted disequality they contradict. The engine replays this list with its own
/// naive mirror of the checker's rules before claiming `Unsat`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AxCertificate {
    /// Axiom instances, in derivation order.
    pub facts: Vec<AxFact>,
    /// `Some` when the contradiction is a disequality whose sides were merged.
    /// `None` when it is two distinct constants forced equal.
    pub clash: Option<Disequality>,
}

/// The engine's array-theory answer with its certificate.
#[derive(Clone, Debug)]
pub enum AxOutcome {
    /// Satisfiable, with a concrete model (kernel-recheckable).
    Sat(ArrayModel),
    /// Unsatisfiable, with the axiom-instance certificate (kernel-recheckable).
    Unsat(AxCertificate),
}

// ---------------------------------------------------------------------------
// Closure machinery
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    EVar(u32),
    EConst(u64),
    Select(usize, usize),
    AVar(u32),
    ConstArr(usize),
    Store(usize, usize, usize),
}

/// Structural interner + union-find with constant-value propagation.
struct Closure {
    ek: BTreeMap<ElemExpr, usize>,
    ak: BTreeMap<ArrayExpr, usize>,
    kinds: Vec<Kind>,
    /// Canonical term per element cell, keyed by cell id.
    eterm: BTreeMap<usize, ElemExpr>,
    /// Canonical term per array cell, keyed by cell id.
    aterm: BTreeMap<usize, ArrayExpr>,
    evar_cell: Vec<Option<usize>>,
    avar_cell: Vec<Option<usize>>,
    parent: Vec<usize>,
    rank: Vec<u8>,
    val: Vec<Option<u64>>,
}

impl Closure {
    fn new() -> Closure {
        Closure {
            ek: BTreeMap::new(),
            ak: BTreeMap::new(),
            kinds: Vec::new(),
            eterm: BTreeMap::new(),
            aterm: BTreeMap::new(),
            evar_cell: Vec::new(),
            avar_cell: Vec::new(),
            parent: Vec::new(),
            rank: Vec::new(),
            val: Vec::new(),
        }
    }

    fn push_cell(&mut self, k: Kind) -> usize {
        let id = self.kinds.len();
        self.kinds.push(k);
        self.parent.push(id);
        self.rank.push(0);
        self.val.push(None);
        id
    }

    fn intern_elem(&mut self, e: &ElemExpr, d: u32) -> Option<usize> {
        if d > MAX_DEPTH {
            return None;
        }
        if let Some(&c) = self.ek.get(e) {
            return Some(c);
        }
        let cell = match e {
            ElemExpr::Var(id) => {
                let id = *id as usize;
                while self.evar_cell.len() <= id {
                    self.evar_cell.push(None);
                }
                let c = self.push_cell(Kind::EVar(id as u32));
                self.evar_cell[id] = Some(c);
                c
            }
            ElemExpr::Const(v) => {
                let c = self.push_cell(Kind::EConst(*v));
                self.val[c] = Some(*v);
                c
            }
            ElemExpr::Select(arr, idx) => {
                let ac = self.intern_array(arr, d + 1)?;
                let ic = self.intern_elem(idx, d + 1)?;
                self.push_cell(Kind::Select(ac, ic))
            }
        };
        self.eterm.insert(cell, e.clone());
        self.ek.insert(e.clone(), cell);
        Some(cell)
    }

    fn intern_array(&mut self, a: &ArrayExpr, d: u32) -> Option<usize> {
        if d > MAX_DEPTH {
            return None;
        }
        if let Some(&c) = self.ak.get(a) {
            return Some(c);
        }
        let cell = match a {
            ArrayExpr::AVar(id) => {
                let id = *id as usize;
                while self.avar_cell.len() <= id {
                    self.avar_cell.push(None);
                }
                let c = self.push_cell(Kind::AVar(id as u32));
                self.avar_cell[id] = Some(c);
                c
            }
            ArrayExpr::ConstArray(v) => {
                let vc = self.intern_elem(v, d + 1)?;
                self.push_cell(Kind::ConstArr(vc))
            }
            ArrayExpr::Store(arr, idx, val) => {
                let bc = self.intern_array(arr, d + 1)?;
                let ic = self.intern_elem(idx, d + 1)?;
                let vc = self.intern_elem(val, d + 1)?;
                self.push_cell(Kind::Store(bc, ic, vc))
            }
        };
        self.aterm.insert(cell, a.clone());
        self.ak.insert(a.clone(), cell);
        Some(cell)
    }

    fn find(&mut self, x: usize) -> usize {
        let mut r = x;
        while self.parent[r] != r {
            r = self.parent[r];
        }
        let mut c = x;
        while self.parent[c] != r {
            let next = self.parent[c];
            self.parent[c] = r;
            c = next;
        }
        r
    }

    /// Unite two cells; returns `true` on a clash (two distinct constants
    /// forced together). Values propagate to the class root.
    fn unite(&mut self, a: usize, b: usize) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return false;
        }
        let clash = matches!((self.val[ra], self.val[rb]), (Some(x), Some(y)) if x != y);
        let vopt = match (self.val[ra], self.val[rb]) {
            (Some(x), _) => Some(x),
            (None, y) => y,
        };
        match self.rank[ra].cmp(&self.rank[rb]) {
            std::cmp::Ordering::Less => self.parent[ra] = rb,
            std::cmp::Ordering::Greater => self.parent[rb] = ra,
            std::cmp::Ordering::Equal => {
                self.parent[rb] = ra;
                self.rank[ra] += 1;
            }
        }
        let root = self.find(ra);
        self.val[root] = vopt;
        clash
    }

    /// Reset only the union-find state, keeping the interning tables.
    fn reset_uf(&mut self) {
        for i in 0..self.parent.len() {
            self.parent[i] = i;
            self.rank[i] = 0;
        }
        for i in 0..self.kinds.len() {
            self.val[i] = match self.kinds[i] {
                Kind::EConst(v) => Some(v),
                _ => None,
            };
        }
    }

    /// Class value at a cell's root (constants propagate here).
    fn root_val(&mut self, c: usize) -> Option<u64> {
        let r = self.find(c);
        self.val[r]
    }
}

/// Destructure a `select` term into `(array term, index term)`.
fn sel_parts(s: &ElemExpr) -> Option<(&ArrayExpr, &ElemExpr)> {
    match s {
        ElemExpr::Select(a, j) => Some((a, j)),
        _ => None,
    }
}

/// Whether cells `a` and `b` are entailed distinct under the current partition:
/// their classes hold different constants, or an asserted disequality joins them.
/// Equality of the indices is never assumed.
fn distinct_classes(cl: &mut Closure, diseqs: &[(usize, usize)], a: usize, b: usize) -> bool {
    let (ra, rb) = (cl.find(a), cl.find(b));
    if ra == rb {
        return false;
    }
    if let (Some(x), Some(y)) = (cl.val[ra], cl.val[rb]) {
        if x != y {
            return true;
        }
    }
    diseqs.iter().any(|&(x, y)| {
        let (rx, ry) = (cl.find(x), cl.find(y));
        (rx == ra && ry == rb) || (rx == rb && ry == ra)
    })
}

/// Apply one fact under the current partition using ONLY its local term shape,
/// exactly as the trusted kernel does. Returns `false` when a precondition
/// does not hold yet (the stratified replay retries later).
fn apply_fact(cl: &mut Closure, f: &AxFact, diseqs: &[(usize, usize)]) -> bool {
    match f {
        AxFact::SelectOfConstArray { select } => apply_sel_const_array(cl, select),
        AxFact::SelectOfStoreIsIndex { select } => apply_sel_store_is_index(cl, select),
        AxFact::SelectOfStoreWalk { select, inner } => {
            apply_sel_store_walk(cl, select, inner, diseqs)
        }
        AxFact::CongruentSelects { left, right } => apply_congruent_selects(cl, left, right),
        // Only produced at the top level by `solve_arrays`, never replayed here.
        AxFact::Extensionality { .. } | AxFact::SplitOnEquality { .. } => false,
    }
}

fn apply_sel_const_array(cl: &mut Closure, select: &ElemExpr) -> bool {
    let Some((arr, _j)) = sel_parts(select) else {
        return false;
    };
    let ArrayExpr::ConstArray(v) = arr else {
        return false;
    };
    let sc = match cl.intern_elem(select, 0) {
        Some(c) => c,
        None => return false,
    };
    let vc = match cl.intern_elem(v, 0) {
        Some(c) => c,
        None => return false,
    };
    if cl.find(sc) != cl.find(vc) {
        cl.unite(sc, vc);
    }
    true
}

fn apply_sel_store_is_index(cl: &mut Closure, select: &ElemExpr) -> bool {
    let Some((arr, j)) = sel_parts(select) else {
        return false;
    };
    let ArrayExpr::Store(_a, i, v) = arr else {
        return false;
    };
    let sc = match cl.intern_elem(select, 0) {
        Some(c) => c,
        None => return false,
    };
    let ic = match cl.ek.get(i.as_ref()).copied() {
        Some(c) => c,
        None => return false,
    };
    let jc = match cl.ek.get(j).copied() {
        Some(c) => c,
        None => return false,
    };
    let vc = match cl.ek.get(v.as_ref()).copied() {
        Some(c) => c,
        None => return false,
    };
    if cl.find(ic) != cl.find(jc) {
        return false; // precondition not yet established
    }
    if cl.find(sc) != cl.find(vc) {
        cl.unite(sc, vc);
    }
    true
}

fn apply_sel_store_walk(
    cl: &mut Closure,
    select: &ElemExpr,
    inner: &ElemExpr,
    diseqs: &[(usize, usize)],
) -> bool {
    let Some((arr, j)) = sel_parts(select) else {
        return false;
    };
    let ArrayExpr::Store(a, i, _v) = arr else {
        return false;
    };
    // The walked-through term must be literally `select(a, j)`.
    let expected = ElemExpr::Select(Box::new((**a).clone()), Box::new((*j).clone()));
    if inner != &expected {
        return false;
    }
    let sc = match cl.intern_elem(select, 0) {
        Some(c) => c,
        None => return false,
    };
    let ic = match cl.ek.get(i.as_ref()).copied() {
        Some(c) => c,
        None => return false,
    };
    let jc = match cl.ek.get(j).copied() {
        Some(c) => c,
        None => return false,
    };
    if !distinct_classes(cl, diseqs, ic, jc) {
        return false; // distinctness not entailed: the walk is unsound here
    }
    let ic2 = match cl.intern_elem(inner, 0) {
        Some(c) => c,
        None => return false,
    };
    if cl.find(sc) != cl.find(ic2) {
        cl.unite(sc, ic2);
    }
    true
}

fn apply_congruent_selects(cl: &mut Closure, left: &ElemExpr, right: &ElemExpr) -> bool {
    let (Some((al, jl)), Some((ar, jr))) = (sel_parts(left), sel_parts(right)) else {
        return false;
    };
    let lc = match cl.intern_elem(left, 0) {
        Some(c) => c,
        None => return false,
    };
    let rc = match cl.intern_elem(right, 0) {
        Some(c) => c,
        None => return false,
    };
    let alc = cl.ak.get(al).copied();
    let jlc = cl.ek.get(jl).copied();
    let arc = cl.ak.get(ar).copied();
    let jrc = cl.ek.get(jr).copied();
    let (Some(alc), Some(jlc), Some(arc), Some(jrc)) = (alc, jlc, arc, jrc) else {
        return false;
    };
    if cl.find(alc) != cl.find(arc) || cl.find(jlc) != cl.find(jrc) {
        return false; // preconditions not yet established
    }
    if cl.find(lc) != cl.find(rc) {
        cl.unite(lc, rc);
    }
    true
}

/// Naive replay of `facts` over a fresh partition seeded with the forced unions.
///
/// Returns `None` when no contradiction is reached, `Some(None)` when some class
/// ends holding two distinct constants, and `Some(Some(i))` when the `i`-th
/// disequality in `diseqs` has both sides in one class. The engine runs this
/// mirror of the kernel's algorithm before it may claim `Unsat`, so only
/// certificates that genuinely replay to a clash ship.
fn replay_clash(
    cl: &mut Closure,
    forced: &[(usize, usize)],
    facts: &[AxFact],
    diseqs: &[(usize, usize)],
) -> Option<Option<usize>> {
    cl.reset_uf();
    let mut clash = false;
    for &(x, y) in forced {
        if cl.find(x) != cl.find(y) && cl.unite(x, y) {
            clash = true;
        }
    }
    let mut consumed = alloc::vec![false; facts.len()];
    loop {
        let mut progress = false;
        for (fi, f) in facts.iter().enumerate() {
            if consumed[fi] {
                continue;
            }
            if apply_fact(cl, f, diseqs) {
                consumed[fi] = true;
                progress = true;
            }
        }
        if !progress || clash {
            break;
        }
    }
    // The kernel rejects any certificate with a fact that never applies, so the
    // mirror must reject it too. Otherwise the engine could claim an UNSAT that the
    // checker refuses.
    if consumed.iter().any(|&c| !c) {
        return None;
    }
    if !clash {
        // Clash scan: two distinct constant kinds in one class.
        'scan: for c in 0..cl.kinds.len() {
            if !matches!(cl.kinds[c], Kind::EConst(_)) {
                continue;
            }
            for d in (c + 1)..cl.kinds.len() {
                if matches!(cl.kinds[d], Kind::EConst(_))
                    && cl.find(c) == cl.find(d)
                    && cl.kinds[c] != cl.kinds[d]
                {
                    clash = true;
                    break 'scan;
                }
            }
        }
    }
    if clash {
        return Some(None);
    }
    let hit = diseqs.iter().position(|&(x, y)| cl.find(x) == cl.find(y));
    hit.map(Some)
}

/// Largest element-variable id mentioned by an element term (`top`), or `None`
/// when the term is deeper than [`MAX_DEPTH`].
fn elem_top(e: &ElemExpr, top: &mut Option<u32>, d: u32) -> Option<()> {
    if d > MAX_DEPTH {
        return None;
    }
    match e {
        ElemExpr::Var(v) => *top = Some(top.map_or(*v, |t| t.max(*v))),
        ElemExpr::Const(_) => {}
        ElemExpr::Select(a, i) => {
            arr_top(a, top, d + 1)?;
            elem_top(i, top, d + 1)?;
        }
    }
    Some(())
}

/// [`elem_top`] for array terms.
fn arr_top(a: &ArrayExpr, top: &mut Option<u32>, d: u32) -> Option<()> {
    if d > MAX_DEPTH {
        return None;
    }
    match a {
        ArrayExpr::AVar(_) => {}
        ArrayExpr::ConstArray(v) => elem_top(v, top, d + 1)?,
        ArrayExpr::Store(b, i, v) => {
            arr_top(b, top, d + 1)?;
            elem_top(i, top, d + 1)?;
            elem_top(v, top, d + 1)?;
        }
    }
    Some(())
}

/// First element-variable id that no assertion mentions and that is at least
/// `evar_count`. Witness indices are drawn from here upward, so they are fresh.
fn witness_base(evar_count: u32, assertions: &[ArrAssertion]) -> Option<u32> {
    let mut top: Option<u32> = None;
    for a in assertions {
        match a {
            ArrAssertion::ElemsEqual(l, r) | ArrAssertion::ElemsDistinct(l, r) => {
                elem_top(l, &mut top, 0)?;
                elem_top(r, &mut top, 0)?;
            }
            ArrAssertion::ArraysEqual(l, r) | ArrAssertion::ArraysDistinct(l, r) => {
                arr_top(l, &mut top, 0)?;
                arr_top(r, &mut top, 0)?;
            }
        }
    }
    let used = match top {
        None => 0,
        Some(t) => t.checked_add(1)?,
    };
    Some(evar_count.max(used))
}

/// Extend the problem with one witness per asserted array disequality: the
/// disequality `select(l, k) != select(r, k)` for a fresh `k`. Returns the extended
/// assertions, the matching [`AxFact::Extensionality`] facts, and the number of
/// element-variable ids in use afterwards.
fn with_witnesses(
    evar_count: u32,
    assertions: &[ArrAssertion],
) -> Option<(Vec<ArrAssertion>, Vec<AxFact>, u32)> {
    let mut next = witness_base(evar_count, assertions)?;
    let mut ext = assertions.to_vec();
    let mut facts = Vec::new();
    for a in assertions {
        if let ArrAssertion::ArraysDistinct(l, r) = a {
            let index = ElemExpr::Var(next);
            next = next.checked_add(1)?;
            ext.push(ArrAssertion::ElemsDistinct(
                ElemExpr::select(l.clone(), index.clone()),
                ElemExpr::select(r.clone(), index.clone()),
            ));
            facts.push(AxFact::Extensionality {
                left: l.clone(),
                right: r.clone(),
                index,
            });
        }
    }
    Some((ext, facts, next))
}

/// Result of one closure pass: a model, a refutation, or no conclusion together
/// with the index pairs whose distinctness it could not establish.
enum Core {
    Sat(ArrayModel),
    Unsat(AxCertificate),
    Stuck(Vec<(ElemExpr, ElemExpr)>),
}

/// Most index pairs tried for a case split, to bound the search.
const MAX_SPLIT_PAIRS: usize = 8;

/// Index terms (the index of each `select` and `store`) of the assertions, deduplicated.
fn index_terms(assertions: &[ArrAssertion]) -> Vec<ElemExpr> {
    fn elem(e: &ElemExpr, out: &mut Vec<ElemExpr>) {
        if let ElemExpr::Select(a, i) = e {
            arr(a, out);
            if !out.contains(i) {
                out.push((**i).clone());
            }
            elem(i, out);
        }
    }
    fn arr(a: &ArrayExpr, out: &mut Vec<ElemExpr>) {
        if let ArrayExpr::Store(b, i, v) = a {
            arr(b, out);
            if !out.contains(i) {
                out.push((**i).clone());
            }
            elem(i, out);
            elem(v, out);
        }
    }
    let mut out = Vec::new();
    for a in assertions {
        match a {
            ArrAssertion::ElemsEqual(l, r) | ArrAssertion::ElemsDistinct(l, r) => {
                elem(l, &mut out);
                elem(r, &mut out);
            }
            ArrAssertion::ArraysEqual(l, r) | ArrAssertion::ArraysDistinct(l, r) => {
                arr(l, &mut out);
                arr(r, &mut out);
            }
        }
    }
    out
}

/// Most open index pairs whose equality a model search tries (2^n closure passes).
const MAX_MODEL_PAIRS: usize = 8;

/// Decide a conjunction of ground array equalities.
///
/// Returns `None` when malformed, too deep, or out of fuel — surfaced
/// downstream as "could not decide", never as a guess.
pub fn solve_arrays(
    avar_count: u32,
    evar_count: u32,
    assertions: &[ArrAssertion],
    fuel_budget: u64,
) -> Option<AxOutcome> {
    let mut fuel = crate::fuel::Fuel::new(fuel_budget);
    let (ext, witness_facts, total) = with_witnesses(evar_count, assertions)?;
    match solve_core(avar_count, total, &ext, &mut fuel)? {
        Core::Sat(mut model) => {
            model.elems.truncate(evar_count as usize);
            Some(AxOutcome::Sat(model))
        }
        Core::Unsat(cert) => {
            let mut facts = witness_facts;
            facts.extend(cert.facts);
            Some(AxOutcome::Unsat(AxCertificate {
                facts,
                clash: cert.clash,
            }))
        }
        Core::Stuck(pending) => {
            // Case split on the index pairs whose distinctness the closure could
            // not establish. Both branches must refute, or the answer is undecided.
            let mut tried: Vec<(ElemExpr, ElemExpr)> = Vec::new();
            for (i, j) in pending.iter().cloned() {
                if tried.len() >= MAX_SPLIT_PAIRS {
                    break;
                }
                if tried.contains(&(i.clone(), j.clone()))
                    || tried.contains(&(j.clone(), i.clone()))
                {
                    continue;
                }
                tried.push((i.clone(), j.clone()));
                let eq_extra = ArrAssertion::ElemsEqual(i.clone(), j.clone());
                let Some(equal) = refute_with(avar_count, total, &ext, eq_extra, &mut fuel) else {
                    continue;
                };
                let neq_extra = ArrAssertion::ElemsDistinct(i.clone(), j.clone());
                let Some(distinct) = refute_with(avar_count, total, &ext, neq_extra, &mut fuel)
                else {
                    continue;
                };
                let mut facts = witness_facts;
                facts.push(AxFact::SplitOnEquality {
                    i,
                    j,
                    equal,
                    distinct,
                });
                return Some(AxOutcome::Unsat(AxCertificate { facts, clash: None }));
            }
            // No split refuted. Search for a model: the closure assumes every open
            // index pair distinct, but a satisfying model may make some of them equal.
            // Each choice adds the chosen equalities; the model is checked against
            // the extended assertions, which imply the input, so it is valid for it.
            let mut pairs: Vec<(ElemExpr, ElemExpr)> = Vec::new();
            // Candidate pairs: the open walk pairs first, then index terms of the input.
            let mut candidates: Vec<(ElemExpr, ElemExpr)> = pending.clone();
            let terms = index_terms(assertions);
            for (n, a) in terms.iter().enumerate() {
                for b in &terms[n + 1..] {
                    candidates.push((a.clone(), b.clone()));
                }
            }
            for (i, j) in candidates {
                let mut top: Option<u32> = None;
                if elem_top(&i, &mut top, 0).is_none() || elem_top(&j, &mut top, 0).is_none() {
                    continue;
                }
                if top.is_some_and(|t| t >= evar_count) {
                    continue; // mentions a witness index, which the input does not have
                }
                if pairs.len() < MAX_MODEL_PAIRS
                    && !pairs.contains(&(i.clone(), j.clone()))
                    && !pairs.contains(&(j.clone(), i.clone()))
                {
                    pairs.push((i, j));
                }
            }
            // Choices of at most two equalities, cheapest first.
            let mut choices: Vec<Vec<usize>> = Vec::new();
            let n = pairs.len().min(8);
            for mask in 0usize..(1 << n) {
                choices.push((0..n).filter(|b| mask & (1 << b) != 0).collect());
            }
            choices.sort_by_key(|c| c.len());
            for chosen in choices {
                let mut extended = assertions.to_vec();
                for &p in &chosen {
                    let (i, j) = &pairs[p];
                    extended.push(ArrAssertion::ElemsEqual(i.clone(), j.clone()));
                }
                if let Core::Sat(mut model) =
                    solve_core(avar_count, evar_count, &extended, &mut fuel)?
                {
                    model.elems.truncate(evar_count as usize);
                    return Some(AxOutcome::Sat(model));
                }
            }
            None
        }
    }
}

/// Refutation of `ext` plus one extra assertion, or `None` if that branch is not
/// refuted (satisfiable, undecided, or out of fuel).
fn refute_with(
    avar_count: u32,
    total: u32,
    ext: &[ArrAssertion],
    extra: ArrAssertion,
    fuel: &mut crate::fuel::Fuel,
) -> Option<AxCertificate> {
    let mut branch = ext.to_vec();
    branch.push(extra);
    match solve_core(avar_count, total, &branch, fuel)? {
        Core::Unsat(cert) => Some(cert),
        Core::Sat(_) | Core::Stuck(_) => None,
    }
}

/// One closure pass over `assertions` (witnesses already included).
fn solve_core(
    avar_count: u32,
    evar_count: u32,
    assertions: &[ArrAssertion],
    fuel: &mut crate::fuel::Fuel,
) -> Option<Core> {
    let mut pending: Vec<(ElemExpr, ElemExpr)> = Vec::new();
    let mut cl = Closure::new();
    for _ in 0..evar_count {
        cl.evar_cell.push(None);
    }
    for _ in 0..avar_count {
        cl.avar_cell.push(None);
    }

    let mut forced: Vec<(usize, usize)> = Vec::new();
    // Disequalities never feed the partition. They are checked after each closure,
    // and a merged pair is a clash. `diseq_terms[i]` names the i-th pair for the
    // certificate.
    let mut diseqs: Vec<(usize, usize)> = Vec::new();
    let mut diseq_terms: Vec<Disequality> = Vec::new();
    for a in assertions {
        match a {
            ArrAssertion::ElemsEqual(l, r) => {
                let x = cl.intern_elem(l, 0)?;
                let y = cl.intern_elem(r, 0)?;
                forced.push((x, y));
            }
            ArrAssertion::ArraysEqual(l, r) => {
                let x = cl.intern_array(l, 0)?;
                let y = cl.intern_array(r, 0)?;
                forced.push((x, y));
            }
            ArrAssertion::ElemsDistinct(l, r) => {
                let x = cl.intern_elem(l, 0)?;
                let y = cl.intern_elem(r, 0)?;
                diseqs.push((x, y));
                diseq_terms.push(Disequality::Elems(l.clone(), r.clone()));
            }
            ArrAssertion::ArraysDistinct(l, r) => {
                let x = cl.intern_array(l, 0)?;
                let y = cl.intern_array(r, 0)?;
                diseqs.push((x, y));
                diseq_terms.push(Disequality::Arrays(l.clone(), r.clone()));
            }
        }
    }

    if !fuel.burn_one() {
        return None;
    }
    cl.reset_uf();
    let mut clash = false;
    for &(x, y) in &forced {
        if cl.find(x) != cl.find(y) && cl.unite(x, y) {
            clash = true;
        }
    }

    let mut facts: Vec<AxFact> = Vec::new();
    let mut queue: Vec<usize> = (0..cl.kinds.len())
        .filter(|&c| matches!(cl.kinds[c], Kind::Select(..)))
        .collect();
    let mut qi = 0usize;
    let mut sel_reg: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    for &s in &queue {
        if let Kind::Select(a, j) = cl.kinds[s] {
            sel_reg.insert((a, j), s);
        }
    }
    let mut cmap: BTreeMap<(usize, usize), usize> = BTreeMap::new();

    let mut changed = true;
    while changed && !clash {
        if !fuel.burn_one() {
            return None;
        }
        changed = false;
        while qi < queue.len() && !clash {
            if !fuel.burn_one() {
                return None;
            }
            let s = queue[qi];
            qi += 1;
            let Kind::Select(ac, jc) = cl.kinds[s] else {
                continue;
            };
            let prep = cl.find(ac);
            match cl.kinds[prep] {
                Kind::ConstArr(vc) => {
                    if cl.find(s) != cl.find(vc) {
                        let st = literal_select(&cl, prep, jc)?;
                        facts.push(AxFact::SelectOfConstArray { select: st });
                        clash = cl.unite(s, vc);
                        changed = true;
                    }
                }
                Kind::Store(b, ic, vc) => {
                    let fi = cl.find(ic);
                    let fj = cl.find(jc);
                    if fi == fj {
                        if cl.find(s) != cl.find(vc) {
                            let st = literal_select(&cl, prep, jc)?;
                            facts.push(AxFact::SelectOfStoreIsIndex { select: st });
                            clash = cl.unite(s, vc);
                            changed = true;
                        }
                    } else if !distinct_classes(&mut cl, &diseqs, ic, jc) {
                        // Distinctness is not entailed, so the walk would be unsound:
                        // leave this select open, and offer the pair for a case split.
                        if let (Some(ti), Some(tj)) =
                            (cl.eterm.get(&ic).cloned(), cl.eterm.get(&jc).cloned())
                        {
                            pending.push((ti, tj));
                        }
                    } else {
                        let (Some(st), Some(bt), Some(jt)) = (
                            literal_select(&cl, prep, jc),
                            cl.aterm.get(&b).cloned(),
                            cl.eterm.get(&jc).cloned(),
                        ) else {
                            return None;
                        };
                        let inner = ElemExpr::Select(Box::new(bt), Box::new(jt));
                        let s2 = match sel_reg.get(&(b, jc)) {
                            Some(&x) => x,
                            None => {
                                let c2 = cl.intern_elem(&inner, 0)?;
                                sel_reg.insert((b, jc), c2);
                                queue.push(c2);
                                c2
                            }
                        };
                        if cl.find(s) != cl.find(s2) {
                            facts.push(AxFact::SelectOfStoreWalk { select: st, inner });
                            clash = cl.unite(s, s2);
                            changed = true;
                        }
                    }
                }
                _ => {}
            }
            match congrue(&mut cl, &mut cmap, s, &mut facts) {
                None => return None,
                Some(true) => clash = true,
                Some(false) => {}
            }
        }
        // Full congruence sweep: representatives may have shifted.
        let snapshot: Vec<usize> = queue.clone();
        for s in snapshot {
            match congrue(&mut cl, &mut cmap, s, &mut facts) {
                None => return None,
                Some(true) => {
                    clash = true;
                    changed = true;
                }
                Some(false) => {}
            }
        }
    }

    if diseqs.iter().any(|&(x, y)| cl.find(x) == cl.find(y)) {
        clash = true;
    }

    if clash {
        let hit = replay_clash(&mut cl, &forced, &facts, &diseqs)?;
        let clash_term = hit.map(|i| diseq_terms[i].clone());
        return Some(Core::Unsat(AxCertificate {
            facts,
            clash: clash_term,
        }));
    }

    // No clash: extract a model and self-check it before claiming Sat.
    let selects: Vec<usize> = (0..cl.kinds.len())
        .filter(|&c| matches!(cl.kinds[c], Kind::Select(..)))
        .collect();
    match build_model(&mut cl, avar_count, evar_count, &selects, assertions) {
        Some(model) => Some(Core::Sat(model)),
        None => Some(Core::Stuck(pending)),
    }
}

/// The literal `select(A, J)` a fact must name, where `A` is the canonical array term
/// of the class representative `arr_cell` (the `store` or `constarray` whose rule
/// fires) and `J` the index term. The checker requires the array argument of a
/// fact's select to be that literal term, so a select cell whose own array is merely
/// equal to a store cannot be used directly.
fn literal_select(cl: &Closure, arr_cell: usize, idx_cell: usize) -> Option<ElemExpr> {
    Some(ElemExpr::Select(
        Box::new(cl.aterm.get(&arr_cell)?.clone()),
        Box::new(cl.eterm.get(&idx_cell)?.clone()),
    ))
}

/// Congruence: register this select under its current representative key and
/// unite it with any earlier select sharing that key.
///
/// * `Some(true)` — united, clash detected.
/// * `Some(false)` — registered or already equal.
/// * `None` — internal invariant break (missing term); caller degrades to
///   "could not decide".
fn congrue(
    cl: &mut Closure,
    cmap: &mut BTreeMap<(usize, usize), usize>,
    s: usize,
    facts: &mut Vec<AxFact>,
) -> Option<bool> {
    let Kind::Select(ac, jc) = cl.kinds[s] else {
        return Some(false);
    };
    let key = (cl.find(ac), cl.find(jc));
    if let Some(&t) = cmap.get(&key) {
        if t != s && cl.find(t) != cl.find(s) {
            let lt = cl.eterm.get(&t).cloned()?;
            let rt = cl.eterm.get(&s).cloned()?;
            facts.push(AxFact::CongruentSelects {
                left: lt,
                right: rt,
            });
            return Some(cl.unite(t, s));
        }
        return Some(false);
    }
    cmap.insert(key, s);
    Some(false)
}

/// Extract a concrete model from the clash-free closure and self-check it.
///
/// Every element class gets one value: its constant if it has one, otherwise a
/// fresh value. Fresh values are distinct from each other and from every constant.
/// Every array class gets a default: that of its constant-array member if it has
/// one, otherwise that of its store base (followed through the chain), otherwise a
/// fresh value. Two array classes with different defaults differ at every index
/// outside their finitely many entries, so asserted disequalities between them hold.
/// Where a disequality is not satisfied, the self-check below fails and the answer
/// is "could not decide", never a wrong `Sat`.
///
/// Returns `None` on any inconsistency.
fn build_model(
    cl: &mut Closure,
    avar_count: u32,
    evar_count: u32,
    selects: &[usize],
    assertions: &[ArrAssertion],
) -> Option<ArrayModel> {
    let elem_val = elem_values(cl);
    let arr_default = array_defaults(cl, &elem_val)?;

    // Element variable values: their class value.
    let mut elems: Vec<u64> = Vec::with_capacity(evar_count as usize);
    for id in 0..evar_count as usize {
        let v = match cl.evar_cell.get(id).copied().flatten() {
            Some(c) => {
                let r = cl.find(c);
                *elem_val.get(&r)?
            }
            None => 0,
        };
        elems.push(v);
    }

    // Array content per class root. A class gets entries from its reads (a `select`
    // of any member at a known index) and its writes (a `store` member). A `store`
    // class also inherits its base class's entries at every other index. Iterate to
    // a fixpoint; the self-check below rejects any model that is not consistent.
    let mut direct: BTreeMap<usize, BTreeMap<u64, u64>> = BTreeMap::new();
    let mut bases: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut members: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
    let mut roots: BTreeSet<usize> = BTreeSet::new();
    for c in 0..cl.kinds.len() {
        match cl.kinds[c] {
            Kind::Store(bc, ic, vc) => {
                let root = cl.find(c);
                let idx = *elem_val.get(&cl.find(ic))?;
                let val = *elem_val.get(&cl.find(vc))?;
                put_entry(&mut direct, root, idx, val)?;
                let base = cl.find(bc);
                bases.entry(root).or_default().push(base);
                members
                    .entry(root)
                    .or_default()
                    .push((cl.find(bc), cl.find(ic)));
                roots.insert(root);
                roots.insert(base);
            }
            Kind::AVar(_) | Kind::ConstArr(_) => {
                roots.insert(cl.find(c));
            }
            Kind::EVar(_) | Kind::EConst(_) | Kind::Select(..) => {}
        }
    }
    // A read through a store, select(store(b, i, v), j), with j != i reads the base b
    // at j. The closure may not have proved j != i, so the model must make the read
    // agree with the value at j in the base. When j == i the value is v (merged).
    for &s in selects {
        let Kind::Select(ac, jc) = cl.kinds[s] else {
            continue;
        };
        let root = cl.find(ac);
        let jv = *elem_val.get(&cl.find(jc))?;
        let sv = *elem_val.get(&cl.find(s))?;
        for &(base, ic) in members.get(&root).into_iter().flatten() {
            if *elem_val.get(&cl.find(ic))? != jv {
                put_entry(&mut direct, base, jv, sv)?;
                roots.insert(base);
            }
        }
    }
    // Reads of array variables, and reads through a store's base, are direct entries.
    for &s in selects {
        let Kind::Select(ac, jc) = cl.kinds[s] else {
            continue;
        };
        let root = cl.find(ac);
        let idx = *elem_val.get(&cl.find(jc))?;
        let val = *elem_val.get(&cl.find(s))?;
        put_entry(&mut direct, root, idx, val)?;
        roots.insert(root);
    }

    let mut content: BTreeMap<usize, BTreeMap<u64, u64>> = BTreeMap::new();
    let limit = roots.len() + 2;
    let mut converged = false;
    for _ in 0..limit {
        let mut changed = false;
        // Downward flow: a store class and its base agree at every index the store
        // does not write, so each class entry is also a requirement on the bases.
        let mut pushes: Vec<(usize, u64, u64)> = Vec::new();
        for (&root, mem) in &members {
            let Some(entries) = content.get(&root) else {
                continue;
            };
            for &(base, ic) in mem {
                let wi = *elem_val.get(&ic)?;
                for (&j, &v) in entries {
                    if j != wi {
                        pushes.push((base, j, v));
                    }
                }
            }
        }
        for (base, j, v) in pushes {
            let fresh = !direct.get(&base).is_some_and(|m| m.contains_key(&j));
            put_entry(&mut direct, base, j, v)?;
            if fresh {
                changed = true;
            }
        }
        for &root in &roots {
            let own = direct.get(&root).cloned().unwrap_or_default();
            let mut inherited: BTreeMap<u64, u64> = BTreeMap::new();
            for b in bases.get(&root).into_iter().flatten() {
                for (&i, &v) in content.get(b).into_iter().flatten() {
                    if own.contains_key(&i) {
                        continue; // a direct write at this index wins
                    }
                    match inherited.get(&i) {
                        Some(&old) if old != v => return None,
                        _ => {
                            inherited.insert(i, v);
                        }
                    }
                }
            }
            let mut merged = own;
            for (i, v) in inherited {
                merged.entry(i).or_insert(v);
            }
            if content.get(&root) != Some(&merged) {
                content.insert(root, merged);
                changed = true;
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged {
        return None;
    }

    // Materialize arrays. Array-equal variables share a class root, so they share
    // default and content.
    let mut arrays: Vec<ConcreteArray> = Vec::with_capacity(avar_count as usize);
    for id in 0..avar_count as usize {
        let (default, entries_map) = match cl.avar_cell.get(id).copied().flatten() {
            Some(cell) => {
                let r = cl.find(cell);
                (
                    *arr_default.get(&r)?,
                    content.get(&r).cloned().unwrap_or_default(),
                )
            }
            None => (0, BTreeMap::new()),
        };
        arrays.push(ConcreteArray {
            default,
            entries: entries_map.into_iter().collect(),
        });
    }

    let model = ArrayModel { arrays, elems };
    if assertions_hold(assertions, &model) == Some(true) {
        Some(model)
    } else {
        None
    }
}

/// Record that array class `root` reads or holds `val` at index `idx`. Two different
/// values at one index in one class are inconsistent, so the model is rejected.
fn put_entry(
    direct: &mut BTreeMap<usize, BTreeMap<u64, u64>>,
    root: usize,
    idx: u64,
    val: u64,
) -> Option<()> {
    let entries = direct.entry(root).or_default();
    match entries.get(&idx) {
        Some(&old) if old != val => None,
        _ => {
            entries.insert(idx, val);
            Some(())
        }
    }
}

/// Smallest value not in `used`, advancing the counter past it. Used to hand out
/// values that are distinct from each other and from every constant.
fn fresh_value(next: &mut u64, used: &BTreeSet<u64>) -> u64 {
    while used.contains(next) {
        *next = next.saturating_add(1);
    }
    let v = *next;
    *next = next.saturating_add(1);
    v
}

/// One value per element class root: its constant, or a fresh value.
fn elem_values(cl: &mut Closure) -> BTreeMap<usize, u64> {
    let mut used: BTreeSet<u64> = BTreeSet::new();
    for kind in &cl.kinds {
        if let Kind::EConst(v) = kind {
            used.insert(*v);
        }
    }
    let is_elem = |k: &Kind| matches!(k, Kind::EVar(_) | Kind::EConst(_) | Kind::Select(..));
    let elem_cells: Vec<usize> = (0..cl.kinds.len())
        .filter(|&c| is_elem(&cl.kinds[c]))
        .collect();

    let mut values: BTreeMap<usize, u64> = BTreeMap::new();
    for &c in &elem_cells {
        if let Some(v) = cl.root_val(c) {
            let r = cl.find(c);
            values.insert(r, v);
        }
    }
    let mut next = 0u64;
    for &c in &elem_cells {
        let r = cl.find(c);
        values
            .entry(r)
            .or_insert_with(|| fresh_value(&mut next, &used));
    }
    values
}

/// One default value per array class root (see [`build_model`]).
fn array_defaults(
    cl: &mut Closure,
    elem_val: &BTreeMap<usize, u64>,
) -> Option<BTreeMap<usize, u64>> {
    fn find_group(parent: &mut BTreeMap<usize, usize>, x: usize) -> usize {
        let mut r = x;
        while parent[&r] != r {
            r = parent[&r];
        }
        let mut c = x;
        while parent[&c] != r {
            let next = parent[&c];
            parent.insert(c, r);
            c = next;
        }
        r
    }

    let array_cells: Vec<usize> = (0..cl.kinds.len())
        .filter(|&c| {
            matches!(
                cl.kinds[c],
                Kind::AVar(_) | Kind::ConstArr(_) | Kind::Store(..)
            )
        })
        .collect();

    // A store has the same default as its base, and equal arrays have equal defaults.
    // Group the classes that these equalities link; a constant array fixes its
    // group's default, and any other group takes a fresh value.
    let mut parent: BTreeMap<usize, usize> = BTreeMap::new();
    for &c in &array_cells {
        let r = cl.find(c);
        parent.entry(r).or_insert(r);
    }
    for &c in &array_cells {
        if let Kind::Store(bc, _, _) = cl.kinds[c] {
            let a = cl.find(c);
            let b = cl.find(bc);
            parent.entry(b).or_insert(b);
            let ra = find_group(&mut parent, a);
            let rb = find_group(&mut parent, b);
            if ra != rb {
                parent.insert(ra, rb);
            }
        }
    }
    let mut group_const: BTreeMap<usize, u64> = BTreeMap::new();
    for &c in &array_cells {
        if let Kind::ConstArr(vc) = cl.kinds[c] {
            let g = find_group(&mut parent, cl.find(c));
            let v = *elem_val.get(&cl.find(vc))?;
            match group_const.get(&g) {
                Some(&old) if old != v => return None,
                _ => {
                    group_const.insert(g, v);
                }
            }
        }
    }

    let used: BTreeSet<u64> = group_const.values().copied().collect();
    let mut next = 0u64;
    let mut group_value: BTreeMap<usize, u64> = BTreeMap::new();
    let roots: Vec<usize> = parent.keys().copied().collect();
    let mut memo: BTreeMap<usize, u64> = BTreeMap::new();
    for r in roots {
        let g = find_group(&mut parent, r);
        let v = match group_const.get(&g) {
            Some(&v) => v,
            None => *group_value
                .entry(g)
                .or_insert_with(|| fresh_value(&mut next, &used)),
        };
        memo.insert(r, v);
    }
    Some(memo)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic)]
mod tests {
    use super::*;

    fn av(id: u32) -> ArrayExpr {
        ArrayExpr::avar(id)
    }
    fn ev(id: u32) -> ElemExpr {
        ElemExpr::var(id)
    }
    fn k(v: u64) -> ElemExpr {
        ElemExpr::konst(v)
    }

    #[test]
    fn sat_same_index_read() {
        // select(store(a, 3, 9), 3) == 9 holds by the axiom itself.
        let sel = ElemExpr::select(ArrayExpr::store(av(0), k(3), k(9)), k(3));
        let asserts = vec![ArrAssertion::ElemsEqual(sel, k(9))];
        match solve_arrays(1, 0, &asserts, 10_000) {
            Some(AxOutcome::Sat(m)) => {
                assert!(assertions_hold(&asserts, &m) == Some(true));
            }
            other => panic!("expected Sat, got {:?}", other.is_some()),
        }
    }

    #[test]
    fn unsat_store_read_conflict() {
        // select(store(a, i, 5), i) == 7 forces 5 == 7: clash.
        let sel = ElemExpr::select(ArrayExpr::store(av(0), ev(0), k(5)), ev(0));
        let asserts = vec![ArrAssertion::ElemsEqual(sel, k(7))];
        match solve_arrays(1, 1, &asserts, 10_000) {
            Some(AxOutcome::Unsat(cert)) => {
                // The certificate must replay to the clash on its own, over
                // exactly the input unions plus the shipped facts.
                let mut cl = Closure::new();
                let mut forced = Vec::new();
                for a in &asserts {
                    if let ArrAssertion::ElemsEqual(l, r) = a {
                        let x = cl.intern_elem(l, 0).unwrap();
                        let y = cl.intern_elem(r, 0).unwrap();
                        forced.push((x, y));
                    }
                }
                assert!(replay_clash(&mut cl, &forced, &cert.facts, &[]) == Some(None));
            }
            other => panic!("expected Unsat, got {:?}", other.is_some()),
        }
    }

    #[test]
    fn unsat_via_congruent_indices() {
        // i == j asserted; select(store(a, i, 5), j) == 6 => clash 5 vs 6,
        // requiring SameIdx over congruence-derived index equality.
        let sel = ElemExpr::select(ArrayExpr::store(av(0), ev(0), k(5)), ev(1));
        let asserts = vec![
            ArrAssertion::ElemsEqual(ev(0), ev(1)),
            ArrAssertion::ElemsEqual(sel, k(6)),
        ];
        assert!(matches!(
            solve_arrays(1, 2, &asserts, 10_000),
            Some(AxOutcome::Unsat(_))
        ));
    }

    #[test]
    fn sat_walkthrough_case() {
        // x = select(store(b, 1, 5), 2); x == 7; select(b, 2) == 7.
        // Satisfiable: b[2] = 7 (the store is elsewhere). Exercises the walk
        // fact and model building through it.
        let sel = ElemExpr::select(ArrayExpr::store(av(0), k(1), k(5)), k(2));
        let selb = ElemExpr::select(av(0), k(2));
        let x = ev(1);
        let asserts = vec![
            ArrAssertion::ElemsEqual(x.clone(), sel),
            ArrAssertion::ElemsEqual(x, k(7)),
            ArrAssertion::ElemsEqual(selb, k(7)),
        ];
        match solve_arrays(1, 2, &asserts, 10_000) {
            Some(AxOutcome::Sat(m)) => {
                assert_eq!(m.elems[1], 7);
                assert!(assertions_hold(&asserts, &m) == Some(true));
            }
            other => panic!("expected Sat, got {:?}", other.is_some()),
        }
    }

    #[test]
    fn sat_array_equality_shares_content() {
        // x == y; select(store(x, 0, 5), 0) == 5. Both x and y must end up
        // with identical content for the asserted equality to hold.
        let sel = ElemExpr::select(ArrayExpr::store(av(0), k(0), k(5)), k(0));
        let asserts = vec![
            ArrAssertion::ArraysEqual(av(0), av(1)),
            ArrAssertion::ElemsEqual(sel, k(5)),
        ];
        match solve_arrays(2, 0, &asserts, 10_000) {
            Some(AxOutcome::Sat(m)) => {
                assert_eq!(m.arrays[0], m.arrays[1]);
                assert!(assertions_hold(&asserts, &m) == Some(true));
            }
            other => panic!("expected Sat, got {:?}", other.is_some()),
        }
    }

    #[test]
    fn const_array_cases() {
        // select(constarray(7), j) == 7 is SAT for any j.
        let sel = ElemExpr::select(ArrayExpr::const_array(k(7)), ev(0));
        let asserts = vec![ArrAssertion::ElemsEqual(sel.clone(), k(7))];
        assert!(matches!(
            solve_arrays(0, 1, &asserts, 10_000),
            Some(AxOutcome::Sat(_))
        ));
        // ...but == 8 is UNSAT.
        let asserts = vec![ArrAssertion::ElemsEqual(sel, k(8))];
        assert!(matches!(
            solve_arrays(0, 1, &asserts, 10_000),
            Some(AxOutcome::Unsat(_))
        ));
    }

    #[test]
    fn fuel_exhaustion_yields_none() {
        let sel = ElemExpr::select(ArrayExpr::store(av(0), ev(0), k(5)), ev(0));
        let asserts = vec![ArrAssertion::ElemsEqual(sel, k(7))];
        assert!(solve_arrays(1, 1, &asserts, 0).is_none());
    }

    #[test]
    fn unsat_array_disequality_of_merged_arrays() {
        // a == b and a != b: the disequality's sides merge, so the certificate names it.
        let asserts = vec![
            ArrAssertion::ArraysEqual(av(0), av(1)),
            ArrAssertion::ArraysDistinct(av(0), av(1)),
        ];
        match solve_arrays(2, 0, &asserts, 10_000) {
            Some(AxOutcome::Unsat(cert)) => {
                assert_eq!(
                    cert.clash,
                    Some(Disequality::Arrays(av(0), av(1))),
                    "the clash must name the asserted disequality"
                );
            }
            other => panic!("expected Unsat, got {:?}", other.is_some()),
        }
    }

    #[test]
    fn unsat_element_disequality_of_merged_elements() {
        let asserts = vec![
            ArrAssertion::ElemsEqual(ev(0), ev(1)),
            ArrAssertion::ElemsDistinct(ev(0), ev(1)),
        ];
        match solve_arrays(0, 2, &asserts, 10_000) {
            Some(AxOutcome::Unsat(cert)) => {
                assert_eq!(cert.clash, Some(Disequality::Elems(ev(0), ev(1))));
            }
            other => panic!("expected Unsat, got {:?}", other.is_some()),
        }
    }

    #[test]
    fn sat_unconstrained_distinct_arrays_and_elements() {
        // Nothing forces these equal, so the model must make them differ.
        let asserts = vec![
            ArrAssertion::ArraysDistinct(av(0), av(1)),
            ArrAssertion::ElemsDistinct(ev(0), ev(1)),
        ];
        match solve_arrays(2, 2, &asserts, 10_000) {
            Some(AxOutcome::Sat(m)) => {
                assert!(assertions_hold(&asserts, &m) == Some(true));
            }
            other => panic!("expected Sat, got {:?}", other.is_some()),
        }
    }

    #[test]
    fn sat_array_distinct_from_its_own_store() {
        // a != store(a, 0, 5): a[0] must not be 5, and the default works.
        let asserts = vec![ArrAssertion::ArraysDistinct(
            av(0),
            ArrayExpr::store(av(0), k(0), k(5)),
        )];
        match solve_arrays(1, 0, &asserts, 10_000) {
            Some(AxOutcome::Sat(m)) => {
                assert!(assertions_hold(&asserts, &m) == Some(true));
            }
            other => panic!("expected Sat, got {:?}", other.is_some()),
        }
    }

    #[test]
    fn same_content_ignores_entries_equal_to_the_default() {
        // store(a, 1, 0) with default 0 has the same content as a itself.
        let plain = ConcreteArray::constant(0);
        let redundant = ConcreteArray {
            default: 0,
            entries: alloc::vec![(1, 0)],
        };
        assert!(plain.same_content(&redundant));
        assert_ne!(plain, redundant, "structural equality differs");
        let different = ConcreteArray {
            default: 0,
            entries: alloc::vec![(1, 7)],
        };
        assert!(!plain.same_content(&different));
    }

    #[test]
    fn fresh_defaults_keep_distinct_classes_apart() {
        // Two unconstrained arrays get different defaults, so they differ.
        let asserts = vec![ArrAssertion::ArraysDistinct(av(0), av(1))];
        match solve_arrays(2, 0, &asserts, 10_000) {
            Some(AxOutcome::Sat(m)) => {
                assert!(m.arrays[0].default != m.arrays[1].default);
            }
            other => panic!("expected Sat, got {:?}", other.is_some()),
        }
    }

    #[test]
    fn walk_through_store_needs_entailed_distinctness() {
        // select(store(a, i, 1), j) != select(a, j) is satisfiable with i == j, so
        // the engine must not derive UNSAT by walking through the store.
        let sel = ElemExpr::select(ArrayExpr::store(av(0), ev(0), k(1)), ev(1));
        let base = ElemExpr::select(av(0), ev(1));
        let asserts = vec![ArrAssertion::ElemsDistinct(sel, base)];
        assert!(!matches!(
            solve_arrays(1, 2, &asserts, 10_000),
            Some(AxOutcome::Unsat(_))
        ));
    }

    #[test]
    fn walk_through_store_with_asserted_distinct_indices_is_unsat() {
        // With i != j asserted, the walk is entailed and the contradiction is genuine.
        let sel = ElemExpr::select(ArrayExpr::store(av(0), ev(0), k(1)), ev(1));
        let base = ElemExpr::select(av(0), ev(1));
        let asserts = vec![
            ArrAssertion::ElemsDistinct(ev(0), ev(1)),
            ArrAssertion::ElemsDistinct(sel, base),
        ];
        assert!(matches!(
            solve_arrays(1, 2, &asserts, 10_000),
            Some(AxOutcome::Unsat(_))
        ));
    }
}
