//! QF_AX answer checking — the trusted kernel's array half.
//!
//! * **SAT** — substitute the claimed [`ArrayModel`] into the original
//!   assertions and re-evaluate them here, with this file's own evaluator.
//!   Models shorter than the declared variable counts are `Inconclusive`,
//!   never silently zero-padded.
//! * **UNSAT** — replay the certificate (`AxCertificate`): each fact is an
//!   axiom instance whose *local* term shape is checked syntactically and
//!   whose precondition is decided by this file's own union-find at
//!   application time. Facts are applied in stratified passes until none can
//!   fire further; UNSAT is confirmed iff some class ends holding two
//!   distinct constants. Nothing about the engine's search is trusted.

use crate::outcome::Outcome;
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;
use tpt_solver_core::array::{
    ArrAssertion, ArrayExpr, ArrayModel, AxCertificate, AxFact, ConcreteArray, Disequality,
    ElemExpr,
};

/// Maximum accepted term depth; deeper inputs are [`Outcome::Inconclusive`].
const MAX_DEPTH: u32 = 2048;

fn eval_elem(e: &ElemExpr, m: &ArrayModel, d: u32) -> Option<u64> {
    if d > MAX_DEPTH {
        return None;
    }
    match e {
        ElemExpr::Var(id) => m.elems.get(*id as usize).copied(),
        ElemExpr::Const(v) => Some(*v),
        ElemExpr::Select(arr, idx) => {
            let a = eval_array(arr, m, d + 1)?;
            Some(a.read(eval_elem(idx, m, d + 1)?))
        }
    }
}

fn eval_array(
    a: &ArrayExpr,
    m: &ArrayModel,
    d: u32,
) -> Option<tpt_solver_core::array::ConcreteArray> {
    use tpt_solver_core::array::ConcreteArray;
    if d > MAX_DEPTH {
        return None;
    }
    match a {
        ArrayExpr::AVar(id) => m.arrays.get(*id as usize).cloned(),
        ArrayExpr::ConstArray(v) => Some(ConcreteArray::constant(eval_elem(v, m, d + 1)?)),
        ArrayExpr::Store(base, idx, val) => {
            let b = eval_array(base, m, d + 1)?;
            let i = eval_elem(idx, m, d + 1)?;
            let v = eval_elem(val, m, d + 1)?;
            Some(b.written(i, v))
        }
    }
}

/// Whether two concrete arrays denote the same function on the whole index
/// universe. Entries equal to the default are dropped first, because they do not
/// change the content.
fn same_content(a: &ConcreteArray, b: &ConcreteArray) -> bool {
    a.default == b.default
        && a.entries
            .iter()
            .filter(|(_, v)| *v != a.default)
            .eq(b.entries.iter().filter(|(_, v)| *v != b.default))
}

/// Verify a claimed SAT model by substituting it into every assertion.
pub fn check_array_model(
    assertions: &[ArrAssertion],
    model: &ArrayModel,
    avar_count: u32,
    evar_count: u32,
) -> Outcome {
    if model.arrays.len() < avar_count as usize || model.elems.len() < evar_count as usize {
        return Outcome::Inconclusive;
    }
    for a in assertions {
        let ok = match a {
            ArrAssertion::ElemsEqual(l, r) => {
                let (Some(x), Some(y)) = (eval_elem(l, model, 0), eval_elem(r, model, 0)) else {
                    return Outcome::Inconclusive;
                };
                x == y
            }
            ArrAssertion::ArraysEqual(l, r) => {
                let (Some(x), Some(y)) = (eval_array(l, model, 0), eval_array(r, model, 0)) else {
                    return Outcome::Inconclusive;
                };
                same_content(&x, &y)
            }
            ArrAssertion::ElemsDistinct(l, r) => {
                let (Some(x), Some(y)) = (eval_elem(l, model, 0), eval_elem(r, model, 0)) else {
                    return Outcome::Inconclusive;
                };
                x != y
            }
            ArrAssertion::ArraysDistinct(l, r) => {
                let (Some(x), Some(y)) = (eval_array(l, model, 0), eval_array(r, model, 0)) else {
                    return Outcome::Inconclusive;
                };
                !same_content(&x, &y)
            }
        };
        if !ok {
            return Outcome::Reject;
        }
    }
    Outcome::Accept
}

// ---------------------------------------------------------------------------
// UNSAT certificate replay
// ---------------------------------------------------------------------------

/// The kernel's own interner + union-find over the assertion terms.
struct KernelAx {
    ek: BTreeMap<ElemExpr, usize>,
    ak: BTreeMap<ArrayExpr, usize>,
    parent: Vec<usize>,
    rank: Vec<u8>,
    /// The cell's own constant, if it is a `Const` term. Immutable after
    /// interning so a merge can never mask which constants a class holds.
    konst: Vec<Option<u64>>,
}

impl KernelAx {
    fn new() -> KernelAx {
        KernelAx {
            ek: BTreeMap::new(),
            ak: BTreeMap::new(),
            parent: Vec::new(),
            rank: Vec::new(),
            konst: Vec::new(),
        }
    }

    fn push(&mut self, k: Option<u64>) -> usize {
        let id = self.parent.len();
        self.parent.push(id);
        self.rank.push(0);
        self.konst.push(k);
        id
    }

    /// Whether cells `a` and `b` are entailed distinct: their classes hold different
    /// constants, or an asserted element disequality joins the two classes. Two
    /// cells that are merely not yet equal are NOT thereby distinct.
    fn distinct(&mut self, a: usize, b: usize, assertions: &[ArrAssertion]) -> bool {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra == rb {
            return false;
        }
        let mut va: Vec<u64> = Vec::new();
        let mut vb: Vec<u64> = Vec::new();
        for c in 0..self.konst.len() {
            if let Some(v) = self.konst[c] {
                let r = self.find(c);
                if r == ra {
                    va.push(v);
                } else if r == rb {
                    vb.push(v);
                }
            }
        }
        if va.iter().any(|x| vb.iter().any(|y| x != y)) {
            return true;
        }
        for asrt in assertions {
            if let ArrAssertion::ElemsDistinct(x, y) = asrt {
                let (Some(cx), Some(cy)) = (self.ie(x, 0), self.ie(y, 0)) else {
                    continue;
                };
                let (rx, ry) = (self.find(cx), self.find(cy));
                if (rx == ra && ry == rb) || (rx == rb && ry == ra) {
                    return true;
                }
            }
        }
        false
    }

    fn ie(&mut self, e: &ElemExpr, d: u32) -> Option<usize> {
        if d > MAX_DEPTH {
            return None;
        }
        if let Some(&c) = self.ek.get(e) {
            return Some(c);
        }
        let c = match e {
            ElemExpr::Var(_) | ElemExpr::Const(_) => {
                let v = match e {
                    ElemExpr::Const(v) => Some(*v),
                    _ => None,
                };
                self.push(v)
            }
            ElemExpr::Select(arr, idx) => {
                self.ia(arr, d + 1)?;
                self.ie(idx, d + 1)?;
                self.push(None)
            }
        };
        self.ek.insert(e.clone(), c);
        Some(c)
    }

    fn ia(&mut self, a: &ArrayExpr, d: u32) -> Option<usize> {
        if d > MAX_DEPTH {
            return None;
        }
        if let Some(&c) = self.ak.get(a) {
            return Some(c);
        }
        let c = match a {
            ArrayExpr::AVar(_) => self.push(None),
            ArrayExpr::ConstArray(v) => {
                self.ie(v, d + 1)?;
                self.push(None)
            }
            ArrayExpr::Store(b, i, v) => {
                self.ia(b, d + 1)?;
                self.ie(i, d + 1)?;
                self.ie(v, d + 1)?;
                self.push(None)
            }
        };
        self.ak.insert(a.clone(), c);
        Some(c)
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

    fn unite(&mut self, a: usize, b: usize) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return;
        }
        match self.rank[ra].cmp(&self.rank[rb]) {
            core::cmp::Ordering::Less => self.parent[ra] = rb,
            core::cmp::Ordering::Greater => self.parent[rb] = ra,
            core::cmp::Ordering::Equal => {
                self.parent[rb] = ra;
                self.rank[ra] += 1;
            }
        }
    }
}

/// Destructure a select term.
fn sel_parts(s: &ElemExpr) -> Option<(&ArrayExpr, &ElemExpr)> {
    match s {
        ElemExpr::Select(a, j) => Some((a, j)),
        _ => None,
    }
}

/// Apply one fact under the kernel's own rules.
///
/// * `Some(true)` — preconditions held and the union is in place.
/// * `Some(false)` — a shape-valid fact whose preconditions do not hold yet
///   (retry in a later stratum).
/// * `None` — malformed term/shape (caller reports `Inconclusive`).
fn apply(k: &mut KernelAx, f: &AxFact, assertions: &[ArrAssertion]) -> Option<bool> {
    match f {
        AxFact::SelectOfConstArray { select } => {
            let (arr, _) = sel_parts(select)?;
            let ArrayExpr::ConstArray(v) = arr else {
                return None;
            };
            let sc = k.ie(select, 0)?;
            let vc = k.ie(v, 0)?;
            if k.find(sc) != k.find(vc) {
                k.unite(sc, vc);
            }
            Some(true)
        }
        AxFact::SelectOfStoreIsIndex { select } => {
            let (arr, j) = sel_parts(select)?;
            let ArrayExpr::Store(_, i, v) = arr else {
                return None;
            };
            let sc = k.ie(select, 0)?;
            let ic = k.ie(i, 0)?;
            let jc = k.ie(j, 0)?;
            let vc = k.ie(v, 0)?;
            if k.find(ic) != k.find(jc) {
                return Some(false); // indices must already be equal
            }
            if k.find(sc) != k.find(vc) {
                k.unite(sc, vc);
            }
            Some(true)
        }
        AxFact::SelectOfStoreWalk { select, inner } => {
            let (arr, j) = sel_parts(select)?;
            let ArrayExpr::Store(a, i, _) = arr else {
                return None;
            };
            // The conclusion term must be literally `select(a, j)`.
            let expected = ElemExpr::Select(Box::new((**a).clone()), Box::new((*j).clone()));
            if inner != &expected {
                return None;
            }
            let sc = k.ie(select, 0)?;
            let ic = k.ie(i, 0)?;
            let jc = k.ie(j, 0)?;
            let ic2 = k.ie(inner, 0)?;
            if !k.distinct(ic, jc, assertions) {
                // Distinctness must be entailed; indices that are merely not yet
                // equal do not license the walk.
                return Some(false);
            }
            if k.find(sc) != k.find(ic2) {
                k.unite(sc, ic2);
            }
            Some(true)
        }
        AxFact::Extensionality { .. } | AxFact::SplitOnEquality { .. } => None,
        AxFact::CongruentSelects { left, right } => {
            let ((al, jl), (ar, jr)) = (sel_parts(left)?, sel_parts(right)?);
            let lc = k.ie(left, 0)?;
            let rc = k.ie(right, 0)?;
            let alc = k.ia(al, 0)?;
            let jlc = k.ie(jl, 0)?;
            let arc = k.ia(ar, 0)?;
            let jrc = k.ie(jr, 0)?;
            if k.find(alc) != k.find(arc) || k.find(jlc) != k.find(jrc) {
                return Some(false); // preconditions not yet established
            }
            if k.find(lc) != k.find(rc) {
                k.unite(lc, rc);
            }
            Some(true)
        }
    }
}

/// Whether `clash` matches one of the input disequalities, in either orientation.
fn asserted_distinct(assertions: &[ArrAssertion], clash: &Disequality) -> bool {
    assertions.iter().any(|a| match (a, clash) {
        (ArrAssertion::ElemsDistinct(a1, a2), Disequality::Elems(c1, c2)) => {
            (a1 == c1 && a2 == c2) || (a1 == c2 && a2 == c1)
        }
        (ArrAssertion::ArraysDistinct(a1, a2), Disequality::Arrays(c1, c2)) => {
            (a1 == c1 && a2 == c2) || (a1 == c2 && a2 == c1)
        }
        _ => false,
    })
}

/// Whether element variable `id` occurs in `e`. Depth beyond [`MAX_DEPTH`] counts as
/// occurring, so the caller refuses the certificate rather than guess.
fn elem_mentions(e: &ElemExpr, id: u32, d: u32) -> bool {
    if d > MAX_DEPTH {
        return true;
    }
    match e {
        ElemExpr::Var(v) => *v == id,
        ElemExpr::Const(_) => false,
        ElemExpr::Select(a, i) => arr_mentions(a, id, d + 1) || elem_mentions(i, id, d + 1),
    }
}

/// [`elem_mentions`] for array terms.
fn arr_mentions(a: &ArrayExpr, id: u32, d: u32) -> bool {
    if d > MAX_DEPTH {
        return true;
    }
    match a {
        ArrayExpr::AVar(_) => false,
        ArrayExpr::ConstArray(v) => elem_mentions(v, id, d + 1),
        ArrayExpr::Store(b, i, v) => {
            arr_mentions(b, id, d + 1) || elem_mentions(i, id, d + 1) || elem_mentions(v, id, d + 1)
        }
    }
}

/// Validate one extensionality fact and return its witness disequality. The pair
/// must be an asserted `ArraysDistinct` (either orientation), the index must be an
/// element variable that no input assertion mentions, and no other witness may use
/// it. Then any model of the input extends with the witness value.
fn witness_pair(
    assertions: &[ArrAssertion],
    f: &AxFact,
    used: &mut Vec<u32>,
) -> Option<(ElemExpr, ElemExpr)> {
    let AxFact::Extensionality { left, right, index } = f else {
        return None;
    };
    let ElemExpr::Var(id) = index else {
        return None;
    };
    let asserted = assertions.iter().any(|a| match a {
        ArrAssertion::ArraysDistinct(x, y) => {
            (x == left && y == right) || (x == right && y == left)
        }
        _ => false,
    });
    if !asserted || used.contains(id) {
        return None;
    }
    let mentioned = assertions.iter().any(|a| match a {
        ArrAssertion::ElemsEqual(l, r) | ArrAssertion::ElemsDistinct(l, r) => {
            elem_mentions(l, *id, 0) || elem_mentions(r, *id, 0)
        }
        ArrAssertion::ArraysEqual(l, r) | ArrAssertion::ArraysDistinct(l, r) => {
            arr_mentions(l, *id, 0) || arr_mentions(r, *id, 0)
        }
    });
    if mentioned {
        return None;
    }
    used.push(*id);
    Some((
        ElemExpr::select(left.clone(), index.clone()),
        ElemExpr::select(right.clone(), index.clone()),
    ))
}

/// Replay an UNSAT certificate against the original assertions.
///
/// Witnesses are validated first and extend the assertions with their disequalities.
/// A single top-level split is accepted only if both branches refute; otherwise the
/// facts are replayed as one closure.
pub fn check_ax_unsat(assertions: &[ArrAssertion], cert: &AxCertificate) -> Outcome {
    let mut ext: Vec<ArrAssertion> = assertions.to_vec();
    let mut used: Vec<u32> = Vec::new();
    let mut rest: Vec<AxFact> = Vec::new();
    for f in &cert.facts {
        match f {
            AxFact::Extensionality { .. } => match witness_pair(assertions, f, &mut used) {
                Some((x, y)) => ext.push(ArrAssertion::ElemsDistinct(x, y)),
                None => return Outcome::Reject,
            },
            other => rest.push(other.clone()),
        }
    }
    let rest_cert = AxCertificate {
        facts: rest,
        clash: cert.clash.clone(),
    };
    if let [AxFact::SplitOnEquality {
        i,
        j,
        equal,
        distinct,
    }] = rest_cert.facts.as_slice()
    {
        if rest_cert.clash.is_some() {
            return Outcome::Reject;
        }
        let mut eq_assertions = ext.clone();
        eq_assertions.push(ArrAssertion::ElemsEqual(i.clone(), j.clone()));
        let mut neq_assertions = ext;
        neq_assertions.push(ArrAssertion::ElemsDistinct(i.clone(), j.clone()));
        let a = refute(&eq_assertions, equal);
        let b = refute(&neq_assertions, distinct);
        return combine_branches(a, b);
    }
    refute(&ext, &rest_cert)
}

/// Accept only when both branch refutations are accepted.
fn combine_branches(a: Outcome, b: Outcome) -> Outcome {
    if a.is_accept() && b.is_accept() {
        Outcome::Accept
    } else if a.is_reject() || b.is_reject() {
        Outcome::Reject
    } else {
        Outcome::Inconclusive
    }
}

/// Replay one closure refutation over `assertions`. Splits and witnesses are not
/// allowed here: the caller has already handled them.
///
/// [`Outcome::Accept`] iff the facts all validate locally and some element
/// class ends holding two distinct constants; [`Outcome::Reject`] when every
/// fact applies cleanly but no contradiction is reached (an engine bug
/// signal); [`Outcome::Inconclusive`] on malformed terms or shapes.
fn refute(assertions: &[ArrAssertion], cert: &AxCertificate) -> Outcome {
    if cert.facts.iter().any(|f| {
        matches!(
            f,
            AxFact::Extensionality { .. } | AxFact::SplitOnEquality { .. }
        )
    }) {
        return Outcome::Reject;
    }
    let mut k = KernelAx::new();
    for a in assertions {
        let ok = match a {
            ArrAssertion::ElemsEqual(l, r) => {
                let (Some(x), Some(y)) = (k.ie(l, 0), k.ie(r, 0)) else {
                    return Outcome::Inconclusive;
                };
                k.unite(x, y);
                true
            }
            ArrAssertion::ArraysEqual(l, r) => {
                let (Some(x), Some(y)) = (k.ia(l, 0), k.ia(r, 0)) else {
                    return Outcome::Inconclusive;
                };
                k.unite(x, y);
                true
            }
            // Disequalities do not merge classes; they are checked after replay.
            ArrAssertion::ElemsDistinct(..) | ArrAssertion::ArraysDistinct(..) => true,
        };
        if !ok {
            return Outcome::Inconclusive;
        }
    }

    // Stratified application: retry facts whose preconditions were not yet
    // established until no further progress is possible.
    let mut consumed = vec![false; cert.facts.len()];
    loop {
        let mut progress = false;
        for (i, f) in cert.facts.iter().enumerate() {
            if consumed[i] {
                continue;
            }
            match apply(&mut k, f, assertions) {
                None => return Outcome::Inconclusive,
                Some(true) => {
                    consumed[i] = true;
                    progress = true;
                }
                Some(false) => {}
            }
        }
        if !progress {
            break;
        }
    }
    if consumed.iter().any(|&c| !c) {
        // A fact that never became applicable means the engine's derivation
        // does not replay — reject rather than accept.
        return Outcome::Reject;
    }

    // Disequality clash: the certificate names an asserted disequality, and its
    // two sides must now lie in one class. A name that is not an input assertion
    // is a fabricated claim, so it is rejected.
    if let Some(clash) = &cert.clash {
        if !asserted_distinct(assertions, clash) {
            return Outcome::Reject;
        }
        return match clash {
            Disequality::Elems(l, r) => {
                let (Some(x), Some(y)) = (k.ie(l, 0), k.ie(r, 0)) else {
                    return Outcome::Inconclusive;
                };
                if k.find(x) == k.find(y) {
                    Outcome::Accept
                } else {
                    Outcome::Reject
                }
            }
            Disequality::Arrays(l, r) => {
                let (Some(x), Some(y)) = (k.ia(l, 0), k.ia(r, 0)) else {
                    return Outcome::Inconclusive;
                };
                if k.find(x) == k.find(y) {
                    Outcome::Accept
                } else {
                    Outcome::Reject
                }
            }
        };
    }

    // Clash: one class holding two distinct constants (constants are tracked
    // immutably per cell, so merges can never mask them).
    for c in 0..k.konst.len() {
        let Some(vc) = k.konst[c] else {
            continue;
        };
        for d in (c + 1)..k.konst.len() {
            let Some(vd) = k.konst[d] else {
                continue;
            };
            if vc != vd && k.find(c) == k.find(d) {
                return Outcome::Accept;
            }
        }
    }
    Outcome::Reject
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic)]
mod tests {
    use super::*;
    use tpt_solver_core::array::{solve_arrays, AxOutcome};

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
    fn model_check_roundtrip_sat() {
        let sel = ElemExpr::select(ArrayExpr::store(av(0), k(3), k(9)), k(3));
        let asserts = vec![ArrAssertion::ElemsEqual(sel, k(9))];
        match solve_arrays(1, 0, &asserts, 10_000) {
            Some(AxOutcome::Sat(m)) => {
                assert!(check_array_model(&asserts, &m, 1, 0).is_accept());
            }
            _ => panic!("expected Sat"),
        }
    }

    #[test]
    fn unsat_replay_roundtrip() {
        // select(store(a, i, 5), i) == 7 is UNSAT; kernel must accept the
        // engine's axiom-instance certificate.
        let sel = ElemExpr::select(ArrayExpr::store(av(0), ev(0), k(5)), ev(0));
        let asserts = vec![ArrAssertion::ElemsEqual(sel, k(7))];
        match solve_arrays(1, 1, &asserts, 10_000) {
            Some(AxOutcome::Unsat(cert)) => {
                assert!(check_ax_unsat(&asserts, &cert).is_accept());
            }
            _ => panic!("expected Unsat"),
        }
    }

    #[test]
    fn fabricated_fact_is_inconclusive() {
        // Assertions are trivially satisfiable, so no certificate can be
        // valid; a fabricated fact whose select does not even have a store as
        // its array argument has an invalid shape: Inconclusive (malformed),
        // never Accept.
        let asserts = vec![ArrAssertion::ElemsEqual(ev(0), k(1))];
        let bogus = ElemExpr::select(av(0), ev(0));
        let cert = tpt_solver_core::array::AxCertificate {
            facts: vec![AxFact::SelectOfStoreIsIndex { select: bogus }],
            clash: None,
        };
        assert!(check_ax_unsat(&asserts, &cert).is_inconclusive());
    }

    #[test]
    fn well_shaped_but_false_certificate_is_rejected() {
        // A shape-valid SameIdx fact whose indices are NOT asserted equal can
        // never become applicable: Reject, not Accept.
        let sel = ElemExpr::select(ArrayExpr::store(av(0), ev(0), k(5)), ev(1));
        let asserts = vec![];
        let cert = tpt_solver_core::array::AxCertificate {
            facts: vec![
                AxFact::SelectOfStoreIsIndex { select: sel },
                AxFact::CongruentSelects {
                    left: ElemExpr::select(av(0), k(1)),
                    right: ElemExpr::select(av(0), k(2)),
                },
            ],
            clash: None,
        };
        assert!(check_ax_unsat(&asserts, &cert).is_reject());
    }

    #[test]
    fn short_model_is_inconclusive() {
        let asserts = vec![ArrAssertion::ArraysEqual(av(0), av(1))];
        let model = ArrayModel {
            arrays: vec![tpt_solver_core::array::ConcreteArray::constant(0)],
            elems: Vec::new(),
        };
        assert!(check_array_model(&asserts, &model, 2, 0).is_inconclusive());
    }

    #[test]
    fn model_violating_a_disequality_is_rejected() {
        let asserts = vec![ArrAssertion::ArraysDistinct(av(0), av(1))];
        let same = ArrayModel {
            arrays: vec![
                tpt_solver_core::array::ConcreteArray::constant(0),
                tpt_solver_core::array::ConcreteArray::constant(0),
            ],
            elems: Vec::new(),
        };
        assert!(check_array_model(&asserts, &same, 2, 0).is_reject());
        let apart = ArrayModel {
            arrays: vec![
                tpt_solver_core::array::ConcreteArray::constant(0),
                tpt_solver_core::array::ConcreteArray::constant(1),
            ],
            elems: Vec::new(),
        };
        assert!(check_array_model(&asserts, &apart, 2, 0).is_accept());
    }

    #[test]
    fn equal_content_with_redundant_entry_is_accepted() {
        // Same function, different entry lists: the kernel must not reject it.
        use tpt_solver_core::array::ConcreteArray;
        let asserts = vec![ArrAssertion::ArraysEqual(av(0), av(1))];
        let model = ArrayModel {
            arrays: vec![
                ConcreteArray::constant(0),
                ConcreteArray {
                    default: 0,
                    entries: vec![(3, 0)],
                },
            ],
            elems: Vec::new(),
        };
        assert!(check_array_model(&asserts, &model, 2, 0).is_accept());
    }

    #[test]
    fn genuine_disequality_clash_is_accepted() {
        let asserts = vec![
            ArrAssertion::ElemsEqual(ev(0), ev(1)),
            ArrAssertion::ElemsDistinct(ev(0), ev(1)),
        ];
        let cert = tpt_solver_core::array::AxCertificate {
            facts: Vec::new(),
            clash: Some(tpt_solver_core::array::Disequality::Elems(ev(0), ev(1))),
        };
        assert!(check_ax_unsat(&asserts, &cert).is_accept());
    }

    #[test]
    fn fabricated_disequality_clash_is_rejected() {
        // The named disequality was never asserted: a fabricated claim.
        let asserts = vec![ArrAssertion::ElemsEqual(ev(0), ev(1))];
        let cert = tpt_solver_core::array::AxCertificate {
            facts: Vec::new(),
            clash: Some(tpt_solver_core::array::Disequality::Elems(ev(0), ev(1))),
        };
        assert!(check_ax_unsat(&asserts, &cert).is_reject());
    }

    #[test]
    fn asserted_disequality_whose_sides_stay_apart_is_rejected() {
        // The disequality is real, but nothing merges its sides, so it is no clash.
        let asserts = vec![ArrAssertion::ElemsDistinct(ev(0), ev(1))];
        let cert = tpt_solver_core::array::AxCertificate {
            facts: Vec::new(),
            clash: Some(tpt_solver_core::array::Disequality::Elems(ev(0), ev(1))),
        };
        assert!(check_ax_unsat(&asserts, &cert).is_reject());
    }

    #[test]
    fn walk_without_entailed_distinctness_is_rejected() {
        // The certificate walks through the store assuming i != j, which nothing
        // asserts: the kernel must refuse it.
        let sel = ElemExpr::select(ArrayExpr::store(av(0), ev(0), k(1)), ev(1));
        let base = ElemExpr::select(av(0), ev(1));
        let asserts = vec![ArrAssertion::ElemsDistinct(sel.clone(), base.clone())];
        let cert = tpt_solver_core::array::AxCertificate {
            facts: vec![tpt_solver_core::array::AxFact::SelectOfStoreWalk {
                select: sel.clone(),
                inner: base.clone(),
            }],
            clash: Some(tpt_solver_core::array::Disequality::Elems(sel, base)),
        };
        assert!(check_ax_unsat(&asserts, &cert).is_reject());
    }

    #[test]
    fn walk_with_asserted_distinct_indices_is_accepted() {
        let sel = ElemExpr::select(ArrayExpr::store(av(0), ev(0), k(1)), ev(1));
        let base = ElemExpr::select(av(0), ev(1));
        let asserts = vec![
            ArrAssertion::ElemsDistinct(ev(0), ev(1)),
            ArrAssertion::ElemsDistinct(sel.clone(), base.clone()),
        ];
        let cert = tpt_solver_core::array::AxCertificate {
            facts: vec![tpt_solver_core::array::AxFact::SelectOfStoreWalk {
                select: sel.clone(),
                inner: base.clone(),
            }],
            clash: Some(tpt_solver_core::array::Disequality::Elems(sel, base)),
        };
        assert!(check_ax_unsat(&asserts, &cert).is_accept());
    }
}
