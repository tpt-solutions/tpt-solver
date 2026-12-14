//! UNSAT certificate checking: RUP/LRAT.
//!
//! A SAT-propositional UNSAT claim is backed by a certificate: a sequence of derived
//! clauses, each of which must be redundant (RUP — *reverse unit propagation*) or
//! asymmetric-tautology (RAT) with respect to the clauses derived before it. If the
//! final derived clause is the empty clause, the original CNF is unsatisfiable.
//!
//! The full, hint-validated LRAT format (validating RAT hints, deletion records, and
//! the precise order) is the Phase 2 deliverable. What is implemented here from day
//! one is the sound core: a correct unit-propagation RUP checker. A clause `C` is RUP
//! derivable iff assuming the negations of all literals of `C` makes the existing
//! clause set yield a conflict by unit propagation. This alone is sufficient to prove
//! UNSAT for purely-RUP proofs and is independently trustworthy.
//!
//! The propagation uses two watched literals per clause, and the checker keeps its
//! top-level assignment across proof steps. Each step then costs work proportional
//! to what its propagation touches, not to the size of the whole database.

extern crate alloc;
use crate::outcome::Outcome;
use alloc::vec;
use alloc::vec::Vec;
use tpt_solver_core::ir::Lit;

/// A single derived clause in a proof, with its (optional) LRAT hint clause ids.
///
/// The hint is *not* required for the RUP soundness check (we recompute via unit
/// propagation), but it is retained so the Phase 2 hint-validated checker can use it.
#[derive(Clone, Debug)]
pub struct LratStep {
    /// The clause literals.
    pub clause: Vec<Lit<()>>,
    /// LRAT hint clause ids (used by the full Phase 2 checker).
    pub hints: Vec<u32>,
}

/// A proof: an ordered sequence of derived clauses ending (for UNSAT) in the empty
/// clause.
#[derive(Clone, Debug, Default)]
pub struct LratProof {
    steps: Vec<LratStep>,
}

impl LratProof {
    /// Build a proof from its steps.
    #[inline]
    pub fn new(steps: Vec<LratStep>) -> LratProof {
        LratProof { steps }
    }

    /// The steps.
    #[inline]
    pub fn steps(&self) -> &[LratStep] {
        &self.steps
    }
}

/// The code of a literal: variable `v` positive is `2v`, negative is `2v + 1`.
#[inline]
fn code_of(lit: &Lit<()>) -> usize {
    let v = lit.var().get() as usize;
    2 * v + usize::from(!lit.is_positive())
}

/// The value of literal `code` under `val`: `1` true, `-1` false, `0` unassigned.
#[inline]
fn lit_value(val: &[i8], code: usize) -> i8 {
    let s = val[code >> 1];
    if code & 1 == 0 {
        s
    } else {
        -s
    }
}

/// An incremental RUP checker over a clause database with two watched literals per
/// clause.
///
/// The top level holds the unit consequences of the clauses added so far. A RUP
/// check assumes the negations of a clause, propagates, and then undoes back to the
/// top level. The watches need no restoring on undo, the usual property of
/// watched-literal propagation.
struct RupChecker {
    var_count: u32,
    /// Per variable: `1` true, `-1` false, `0` unassigned.
    val: Vec<i8>,
    /// Clauses of two or more literals. The first two literals are watched.
    clauses: Vec<Vec<usize>>,
    /// Per literal code: the clauses that watch it.
    watches: Vec<Vec<usize>>,
    /// Literal codes made true, in order. The prefix up to the top level is kept.
    trail: Vec<usize>,
    /// Number of trail entries already propagated.
    qhead: usize,
    /// The top level is already contradictory, so every clause is RUP.
    top_conflict: bool,
}

impl RupChecker {
    fn new(var_count: u32) -> RupChecker {
        let n = var_count as usize + 1;
        RupChecker {
            var_count,
            val: vec![0; n],
            clauses: Vec::new(),
            watches: vec![Vec::new(); 2 * n],
            trail: Vec::new(),
            qhead: 0,
            top_conflict: false,
        }
    }

    /// The codes of `lits`, or `None` if a variable is out of range.
    fn codes(&self, lits: &[Lit<()>]) -> Option<Vec<usize>> {
        let mut out = Vec::with_capacity(lits.len());
        for lit in lits {
            if lit.var().get() > self.var_count {
                return None;
            }
            out.push(code_of(lit));
        }
        Some(out)
    }

    /// Makes literal `code` true and records it on the trail.
    fn assign(&mut self, code: usize) {
        self.val[code >> 1] = if code & 1 == 0 { 1 } else { -1 };
        self.trail.push(code);
    }

    /// Propagates the trail from `qhead`. Returns `true` on a conflict.
    fn propagate(&mut self) -> bool {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            let falsified = p ^ 1;
            let mut watching = core::mem::take(&mut self.watches[falsified]);
            let mut keep = 0;
            let mut i = 0;
            let mut conflict = false;
            while i < watching.len() {
                let ci = watching[i];
                i += 1;
                let clause = &mut self.clauses[ci];
                if clause[0] == falsified {
                    clause.swap(0, 1);
                }
                // The other watch is true: the clause is satisfied, keep watching.
                if lit_value(&self.val, clause[0]) == 1 {
                    watching[keep] = ci;
                    keep += 1;
                    continue;
                }
                // Look for a literal that is not false to watch instead.
                let replacement =
                    (2..clause.len()).find(|&k| lit_value(&self.val, clause[k]) != -1);
                if let Some(k) = replacement {
                    clause.swap(1, k);
                    let new_watch = clause[1];
                    self.watches[new_watch].push(ci);
                    continue;
                }
                // No replacement: the clause is unit on `clause[0]`, or conflicting.
                watching[keep] = ci;
                keep += 1;
                let first = clause[0];
                match lit_value(&self.val, first) {
                    0 => {
                        self.val[first >> 1] = if first & 1 == 0 { 1 } else { -1 };
                        self.trail.push(first);
                    }
                    -1 => {
                        conflict = true;
                        break;
                    }
                    _ => {}
                }
            }
            // On a conflict, keep the watches that were not yet visited.
            while i < watching.len() {
                watching[keep] = watching[i];
                keep += 1;
                i += 1;
            }
            watching.truncate(keep);
            self.watches[falsified] = watching;
            if conflict {
                return true;
            }
        }
        false
    }

    /// Adds a clause to the top level. Returns `false` on malformed input.
    fn add(&mut self, lits: &[Lit<()>]) -> bool {
        let Some(mut c) = self.codes(lits) else {
            return false;
        };
        if self.top_conflict {
            return true;
        }
        c.sort_unstable();
        c.dedup();
        // A tautology holds in every assignment, so it never propagates or conflicts.
        // Its two codes 2v and 2v+1 are adjacent once sorted.
        if c.windows(2).any(|w| w[0] ^ 1 == w[1]) {
            return true;
        }
        match c.len() {
            0 => self.top_conflict = true,
            1 => match lit_value(&self.val, c[0]) {
                1 => {}
                -1 => self.top_conflict = true,
                _ => self.assign(c[0]),
            },
            _ => {
                // Non-false literals first, so the watches sit on them when possible.
                c.sort_by_key(|&x| lit_value(&self.val, x) == -1);
                let (first, second) = (c[0], c[1]);
                if lit_value(&self.val, first) == -1 {
                    self.top_conflict = true;
                } else {
                    let unit =
                        lit_value(&self.val, first) == 0 && lit_value(&self.val, second) == -1;
                    let ci = self.clauses.len();
                    self.watches[first].push(ci);
                    self.watches[second].push(ci);
                    self.clauses.push(c);
                    if unit {
                        self.assign(first);
                    }
                }
            }
        }
        if !self.top_conflict && self.propagate() {
            self.top_conflict = true;
        }
        true
    }

    /// Whether `derived` is RUP with respect to the clauses added so far.
    ///
    /// Returns [`Outcome::Accept`] if assuming the negations of `derived` forces a
    /// conflict, [`Outcome::Reject`] if not, and [`Outcome::Inconclusive`] on a
    /// literal outside the variable range.
    fn check(&mut self, derived: &[Lit<()>]) -> Outcome {
        if self.top_conflict {
            return Outcome::Accept;
        }
        let Some(codes) = self.codes(derived) else {
            return Outcome::Inconclusive;
        };
        let mark = self.trail.len();
        let mut conflict = false;
        for &c in &codes {
            let neg = c ^ 1;
            match lit_value(&self.val, neg) {
                1 => {}
                -1 => {
                    conflict = true;
                    break;
                }
                _ => self.assign(neg),
            }
        }
        if !conflict {
            conflict = self.propagate();
        }
        // Undo back to the top level, which is fully propagated.
        while self.trail.len() > mark {
            if let Some(code) = self.trail.pop() {
                self.val[code >> 1] = 0;
            }
        }
        self.qhead = mark;
        if conflict {
            Outcome::Accept
        } else {
            Outcome::Reject
        }
    }
}

/// Check whether `derived` is RUP with respect to `database` (the clauses already
/// established, including the original CNF).
///
/// Returns [`Outcome::Accept`] if assuming the negations of `derived`'s literals
/// forces a conflict (so `derived` is redundant and may be added), [`Outcome::Reject`]
/// if no conflict is forced, and [`Outcome::Inconclusive`] on malformed input (a
/// literal outside `[1, var_count]`).
#[inline]
pub fn check_rup(database: &[Vec<Lit<()>>], derived: &[Lit<()>], var_count: u32) -> Outcome {
    if var_count == 0 {
        return Outcome::Inconclusive;
    }
    let mut rup = RupChecker::new(var_count);
    for clause in database {
        if !rup.add(clause) {
            return Outcome::Inconclusive;
        }
    }
    rup.check(derived)
}

/// Verify a full proof: every step must be RUP-derivable from the original CNF plus
/// the previously-accepted steps. If the last step is the empty clause, the formula
/// is UNSAT.
///
/// Returns [`Outcome::Accept`] only if the proof is both internally valid *and* ends
/// in the empty clause; [`Outcome::Reject`] if a step fails RUP or the proof does not
/// end in contradiction; [`Outcome::Inconclusive`] on malformed input.
#[inline]
pub fn check_proof(cnf: &[Vec<Lit<()>>], proof: &LratProof, var_count: u32) -> Outcome {
    if var_count == 0 {
        return Outcome::Reject;
    }
    let mut rup = RupChecker::new(var_count);
    for clause in cnf {
        if !rup.add(clause) {
            return Outcome::Reject;
        }
    }
    for step in proof.steps() {
        if rup.check(&step.clause) != Outcome::Accept {
            return Outcome::Reject;
        }
        if !rup.add(&step.clause) {
            return Outcome::Reject;
        }
    }
    // UNSAT requires the final derived clause to be empty (a contradiction).
    match proof.steps().last() {
        Some(last) if last.clause.is_empty() => Outcome::Accept,
        _ => Outcome::Reject,
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
pub(crate) fn var(id: u32) -> tpt_solver_core::ir::VarId<()> {
    tpt_solver_core::ir::VarId::new(id).expect("non-zero var id")
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use tpt_solver_core::ir::Lit;

    #[test]
    fn rup_empty_clause_is_accept() {
        // (x1) (!x1) -> deriving empty clause is RUP.
        let db = vec![vec![Lit::new(var(1), true)], vec![Lit::new(var(1), false)]];
        assert_eq!(check_rup(&db, &[], 1), Outcome::Accept);
    }

    #[test]
    fn negative_unit_clause_alone_is_satisfiable_not_rup_empty() {
        // (!x1) alone is satisfiable (x1 = false); it must NOT let the checker
        // derive the empty clause (which would falsely certify UNSAT).
        let db = vec![vec![Lit::new(var(1), false)]];
        assert_eq!(check_rup(&db, &[], 1), Outcome::Reject);
    }

    #[test]
    fn chained_propagation_respects_polarity() {
        // x1, (!x1 or x2), (!x2 or !x3): the only models have x3 = false.
        let db = vec![
            vec![Lit::new(var(1), true)],
            vec![Lit::new(var(1), false), Lit::new(var(2), true)],
            vec![Lit::new(var(2), false), Lit::new(var(3), false)],
        ];
        // (x3) is NOT entailed (x1=T,x2=T,x3=F is a model of the database).
        assert_eq!(
            check_rup(&db, &[Lit::new(var(3), true)], 3),
            Outcome::Reject
        );
        // (!x3) IS entailed.
        assert_eq!(
            check_rup(&db, &[Lit::new(var(3), false)], 3),
            Outcome::Accept
        );
    }

    #[test]
    fn non_rup_is_reject() {
        let db = vec![vec![Lit::new(var(1), true)]];
        // (x2) is not derivable from (x1).
        assert_eq!(
            check_rup(&db, &[Lit::new(var(2), true)], 2),
            Outcome::Reject
        );
    }

    #[test]
    fn full_proof_accepts() {
        let cnf = vec![vec![Lit::new(var(1), true)], vec![Lit::new(var(1), false)]];
        let proof = LratProof::new(vec![LratStep {
            clause: vec![],
            hints: vec![],
        }]);
        assert_eq!(check_proof(&cnf, &proof, 1), Outcome::Accept);
    }

    #[test]
    fn proof_without_empty_end_is_reject() {
        let proof = LratProof::new(vec![LratStep {
            clause: vec![Lit::new(var(1), true)],
            hints: vec![],
        }]);
        assert_eq!(check_proof(&[], &proof, 1), Outcome::Reject);
    }

    #[test]
    fn rup_clause_with_repeated_literal_still_propagates() {
        // (x1 v x1 v x2), (!x1 v x3), (!x1 v !x3). With !x2 assumed, the repeated x1
        // is one open literal, so x1 is forced true; then x3 and !x3 clash. No other
        // clause forces x1, so the conflict needs the repeated-literal propagation.
        let db = vec![
            vec![
                Lit::new(var(1), true),
                Lit::new(var(1), true),
                Lit::new(var(2), true),
            ],
            vec![Lit::new(var(1), false), Lit::new(var(3), true)],
            vec![Lit::new(var(1), false), Lit::new(var(3), false)],
        ];
        assert_eq!(
            check_rup(&db, &[Lit::new(var(2), true)], 3),
            Outcome::Accept
        );
    }

    #[test]
    fn rup_empty_clause_in_database_is_accept() {
        // A formula that contains the empty clause is UNSAT, so [] is RUP.
        let db: Vec<Vec<Lit<()>>> = vec![Vec::new(), vec![Lit::new(var(1), true)]];
        assert_eq!(check_rup(&db, &[], 1), Outcome::Accept);
    }

    #[test]
    fn rup_tautological_clause_forces_nothing() {
        // (x1 v !x1 v x2) is always satisfied, so (!x2) does not make it a unit and
        // the empty clause is not RUP.
        let db = vec![
            vec![
                Lit::new(var(1), true),
                Lit::new(var(1), false),
                Lit::new(var(2), true),
            ],
            vec![Lit::new(var(2), false)],
        ];
        assert_eq!(check_rup(&db, &[], 2), Outcome::Reject);
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod watched_tests {
    use super::*;
    use tpt_solver_core::ir::VarId;

    fn lit(id: u32, positive: bool) -> Lit<()> {
        Lit::new(VarId::new(id).unwrap(), positive)
    }

    #[test]
    fn long_implication_chain_is_rup_and_leaves_no_state_behind() {
        let n: u32 = 300;
        let mut db: Vec<Vec<Lit<()>>> = vec![vec![lit(1, true)]];
        for i in 1..n {
            db.push(vec![lit(i, false), lit(i + 1, true)]);
        }
        let goal = [lit(n, true)];
        assert_eq!(check_rup(&db, &goal, n), Outcome::Accept);
        // Without the unit, the goal is not implied. The earlier check must not leak.
        assert_eq!(check_rup(&db[1..], &goal, n), Outcome::Reject);
        // Repeating the check gives the same answer.
        assert_eq!(check_rup(&db, &goal, n), Outcome::Accept);
    }

    #[test]
    fn proof_steps_build_on_each_other() {
        // (x1 v x2), (!x1 v x3), (!x2 v x3), (!x3 v x4), (!x4): derive x3, then x4,
        // then the empty clause.
        let cnf = vec![
            vec![lit(1, true), lit(2, true)],
            vec![lit(1, false), lit(3, true)],
            vec![lit(2, false), lit(3, true)],
            vec![lit(3, false), lit(4, true)],
            vec![lit(4, false)],
        ];
        let step = |clause: Vec<Lit<()>>| LratStep {
            clause,
            hints: vec![],
        };
        let proof = LratProof::new(vec![
            step(vec![lit(3, true)]),
            step(vec![lit(4, true)]),
            step(vec![]),
        ]);
        assert_eq!(check_proof(&cnf, &proof, 4), Outcome::Accept);
        // On a satisfiable formula, a clause that is not implied is rejected: (x1) is
        // not RUP from (x1 v x2), (!x2 v x3), since x1 = false, x2 = true is a model.
        let sat = vec![
            vec![lit(1, true), lit(2, true)],
            vec![lit(2, false), lit(3, true)],
        ];
        let bad = LratProof::new(vec![step(vec![lit(1, true)]), step(vec![])]);
        assert_eq!(check_proof(&sat, &bad, 3), Outcome::Reject);
    }
}
