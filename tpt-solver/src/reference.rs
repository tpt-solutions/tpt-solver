//! A small, correct reference DPLL solver.
//!
//! This is **not** the optimized engine (that lives, untrusted, in
//! `tpt-solver-core`). It exists as:
//!
//! 1. A *reference oracle* for differential testing (Phase 1 onward).
//! 2. The Phase 4 "fallback tier 3" solver — simpler and more exhaustively tested
//!    than the aggressive engine, used when the checker rejects an optimized answer.
//!
//! Every answer it produces is still validated by [`tpt_solver_check`]; nothing here
//! is trusted blindly.

use tpt_solver_check::dpllt::{check_dpllt_sat, check_gomory_lemma, check_theory_lemma};
use tpt_solver_check::lra::check_farkas;
use tpt_solver_check::lrat::{check_proof, LratProof, LratStep};
use tpt_solver_check::outcome::Outcome;
use tpt_solver_check::sat::{check_model, Cnf, Model};
use tpt_solver_core::dpllt::{self, DptOutcome, DptProblem, LemmaCert};
use tpt_solver_core::engine::SolveResult;
use tpt_solver_core::ir::{Lit, VarId};
use tpt_solver_core::lra::{fourier_motzkin_with_fuel, FarkasCertificate, FmResult, LinConstraint};
use tpt_solver_core::rational::Rational;
use tpt_solver_core::sat::SatAnswer;

/// A formula in simple (non-branded) CNF: each literal is `var` (positive) or `-var`
/// (negative), `var` in `1..=var_count`.
///
/// Invariant: no literal is `0`. The parsers in this crate never produce one, and
/// [`Problem::as_cnf`] relies on it. Fields are public, so a hand-built problem that
/// breaks it panics there rather than being silently weakened.
#[derive(Clone, Debug)]
pub struct Problem {
    /// Number of variables; literals range over `1..=var_count`.
    pub var_count: u32,
    /// The clauses, each a list of signed literals. Clause order is preserved.
    pub clauses: Vec<Vec<i32>>,
}

impl Problem {
    /// The same problem expressed as a [`Cnf`] for the checker.
    ///
    /// # Panics
    ///
    /// If a literal is `0` (violating the [`Problem`] invariant).
    pub fn as_cnf(&self) -> Cnf {
        let clauses = self
            .clauses
            .iter()
            .map(|c| {
                c.iter()
                    .map(|&l| {
                        let v =
                            VarId::new(l.unsigned_abs()).expect("Problem literal must be non-zero");
                        Lit::new(v, l > 0)
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        Cnf::new(clauses)
    }
}

/// The result of the reference solver.
#[derive(Clone, Debug)]
pub struct RefResult {
    /// The claim: `Sat`, `Unsat`, or `Unknown` when fuel ran out.
    pub outcome: tpt_solver_core::engine::SolveResult,
    /// The model (var `i` -> `true`/`false`), present only on `Sat`.
    pub model: Option<Vec<bool>>,
}

/// Solve `problem` with a bounded DPLL search. Returns [`RefResult`] with
/// `SolveResult::Unknown` if the
/// step budget (fuel) is exhausted before a decision.
pub fn solve(problem: &Problem, fuel: u64) -> RefResult {
    let n = problem.var_count as usize;
    let mut assign = vec![None; n];
    // Pre-convert clauses to (var0, polarity) pairs.
    let clauses: Vec<Vec<(usize, bool)>> = problem
        .clauses
        .iter()
        .map(|c| {
            c.iter()
                .map(|&l| ((l.unsigned_abs() as usize) - 1, l > 0))
                .collect()
        })
        .collect();

    let mut steps = 0u64;
    if dpll(&clauses, &mut assign, &mut steps, fuel) {
        RefResult {
            outcome: tpt_solver_core::engine::SolveResult::Sat,
            model: Some(assign.into_iter().map(|x| x.unwrap_or(false)).collect()),
        }
    } else if steps >= fuel {
        RefResult {
            outcome: tpt_solver_core::engine::SolveResult::Unknown,
            model: None,
        }
    } else {
        RefResult {
            outcome: tpt_solver_core::engine::SolveResult::Unsat,
            model: None,
        }
    }
}

fn satisfies(clauses: &[Vec<(usize, bool)>], assign: &[Option<bool>]) -> bool {
    for clause in clauses {
        let mut ok = false;
        for &(v, pol) in clause {
            match assign[v] {
                Some(val) if val == pol => {
                    ok = true;
                    break;
                }
                _ => {}
            }
        }
        if !ok {
            return false;
        }
    }
    true
}

fn dpll(
    clauses: &[Vec<(usize, bool)>],
    assign: &mut [Option<bool>],
    steps: &mut u64,
    fuel: u64,
) -> bool {
    if *steps >= fuel {
        return false;
    }
    *steps += 1;

    if satisfies(clauses, assign) {
        return true;
    }

    // Unit propagation: a clause with exactly one unassigned literal forces it.
    let mut changed = true;
    while changed {
        changed = false;
        for clause in clauses {
            let mut unassigned: Option<(usize, bool)> = None;
            let mut unassigned_count = 0usize;
            let mut satisfied = false;
            for &(v, pol) in clause {
                match assign[v] {
                    Some(val) if val == pol => {
                        satisfied = true;
                    }
                    Some(_) => {}
                    None => {
                        unassigned_count += 1;
                        if unassigned.is_none() {
                            unassigned = Some((v, pol));
                        }
                    }
                }
            }
            if satisfied {
                continue;
            }
            if unassigned_count == 0 {
                return false; // all assigned, none satisfied => conflict
            }
            if unassigned_count == 1 {
                if let Some((v, pol)) = unassigned {
                    if assign[v].is_none() {
                        assign[v] = Some(pol);
                        changed = true;
                    }
                }
            }
        }
    }

    // Pick an unassigned variable and branch.
    let branch = assign.iter().position(|a| a.is_none());
    match branch {
        None => satisfies(clauses, assign),
        Some(v) => {
            for guess in [true, false] {
                assign[v] = Some(guess);
                if dpll(clauses, assign, steps, fuel) {
                    return true;
                }
                assign[v] = None;
            }
            false
        }
    }
}

/// Solve and then validate the answer through the trusted checker, returning the
/// checker's three-way verdict plus the engine's raw claim.
pub fn solve_and_check(
    problem: &Problem,
    fuel: u64,
) -> (tpt_solver_core::engine::SolveResult, Outcome) {
    let result = solve(problem, fuel);
    let verdict = match &result.model {
        Some(model) => {
            let mut lits: Vec<Lit<()>> = Vec::with_capacity(model.len());
            for (i, &b) in model.iter().enumerate() {
                if let Some(v) = VarId::new((i as u32) + 1) {
                    lits.push(Lit::new(v, b));
                }
            }
            let cnf = problem.as_cnf();
            tpt_solver_check::sat::check_model(&cnf, &Model::from_lits(lits), problem.var_count)
        }
        None => Outcome::Inconclusive,
    };
    (result.outcome, verdict)
}

/// Validate a raw CDCL [`SatAnswer`] against `problem` through the trusted
/// checker. Returns the engine's claim and the checker's three-way verdict.
///
/// * **SAT** — the model is re-substituted into the original CNF (`check_model`).
/// * **UNSAT** — the emitted LRAT-style proof is re-validated clause-by-clause via
///   [`check_proof`] (each step must be RUP-derivable from the original clauses plus
///   earlier steps, ending in the empty clause).
///
/// Shared by [`solve_and_check_cdcl`] and the portfolio race in
/// [`crate::portfolio`] — every CDCL answer, however it was produced, goes
/// through this exact same trusted-checker logic.
pub fn check_cdcl_answer(problem: &Problem, ans: SatAnswer) -> (SolveResult, Outcome) {
    match ans.result {
        SolveResult::Sat => {
            let verdict = match ans.model {
                Some(model) => {
                    let lits: Vec<Lit<()>> = model
                        .iter()
                        .enumerate()
                        .filter_map(|(i, &b)| VarId::new((i as u32) + 1).map(|v| Lit::new(v, b)))
                        .collect();
                    let cnf = problem.as_cnf();
                    check_model(&cnf, &Model::from_lits(lits), problem.var_count)
                }
                None => Outcome::Inconclusive,
            };
            (SolveResult::Sat, verdict)
        }
        SolveResult::Unsat => {
            let steps: Vec<LratStep> = ans
                .proof
                .iter()
                .map(|cl| LratStep {
                    clause: cl
                        .iter()
                        .filter_map(|&l| VarId::new(l.unsigned_abs()).map(|v| Lit::new(v, l > 0)))
                        .collect(),
                    hints: Vec::new(),
                })
                .collect();
            let proof = LratProof::new(steps);
            let cnf = problem.as_cnf();
            let verdict = check_proof(cnf.clauses(), &proof, problem.var_count);
            (SolveResult::Unsat, verdict)
        }
        SolveResult::Unknown => (SolveResult::Unknown, Outcome::Inconclusive),
    }
}

/// Solve with the optimized CDCL engine ([`tpt_solver_core::sat`]) and validate the
/// answer through the trusted checker. Returns the engine's claim and the checker's
/// three-way verdict.
pub fn solve_and_check_cdcl(problem: &Problem, fuel: u64) -> (SolveResult, Outcome) {
    let ans = tpt_solver_core::sat::solve_cnf(problem.var_count, &problem.clauses, fuel);
    check_cdcl_answer(problem, ans)
}

/// A solver answer after the trusted checker has looked at it, together with the
/// witness it checked: the model on SAT, the LRAT proof on UNSAT.
#[derive(Clone, Debug)]
pub struct Certified {
    /// The engine's claim.
    pub claim: SolveResult,
    /// The checker's three-way verdict on `claim` and its witness.
    pub verdict: Outcome,
    /// Model (variable `i + 1` is index `i`), present on a SAT claim that had one.
    pub model: Option<Vec<bool>>,
    /// The proof the checker validated, present on an UNSAT claim.
    pub proof: Option<LratProof>,
}

/// Check a raw CDCL [`SatAnswer`] and keep its model and proof alongside the verdict.
pub fn certify_cdcl_answer(problem: &Problem, ans: SatAnswer) -> Certified {
    let model = ans.model.clone();
    let (claim, verdict, proof) = check_cdcl_answer_with_proof(problem, ans);
    Certified {
        claim,
        verdict,
        model,
        proof,
    }
}

/// Like [`check_cdcl_answer`], but also hands back the checked [`LratProof`] on an
/// UNSAT claim (`None` for SAT/Unknown) — used by `--emit-proof` so the exact
/// certificate the kernel just validated can be dumped for external re-verification.
pub fn check_cdcl_answer_with_proof(
    problem: &Problem,
    ans: SatAnswer,
) -> (SolveResult, Outcome, Option<LratProof>) {
    if ans.result != SolveResult::Unsat {
        let (claim, verdict) = check_cdcl_answer(problem, ans);
        return (claim, verdict, None);
    }
    let steps: Vec<LratStep> = ans
        .proof
        .iter()
        .map(|cl| LratStep {
            clause: cl
                .iter()
                .filter_map(|&l| VarId::new(l.unsigned_abs()).map(|v| Lit::new(v, l > 0)))
                .collect(),
            hints: Vec::new(),
        })
        .collect();
    let proof = LratProof::new(steps);
    let cnf = problem.as_cnf();
    let verdict = check_proof(cnf.clauses(), &proof, problem.var_count);
    (SolveResult::Unsat, verdict, Some(proof))
}

/// Like [`solve_and_check_cdcl`], but also returns the [`LratProof`] on UNSAT.
pub fn solve_and_check_cdcl_with_proof(
    problem: &Problem,
    fuel: u64,
) -> (SolveResult, Outcome, Option<LratProof>) {
    let ans = tpt_solver_core::sat::solve_cnf(problem.var_count, &problem.clauses, fuel);
    check_cdcl_answer_with_proof(problem, ans)
}

/// Solve a QF_LRA problem: Fourier–Motzkin decides feasibility and emits a Farkas
/// certificate on UNSAT, while a Simplex pass extracts a model on SAT. Both answers
/// are validated through the trusted kernel.
///
/// * **UNSAT** — the prover emits a Farkas certificate, re-checked coefficient-by-
///   coefficient by [`check_farkas`].
/// * **SAT** — Simplex extracts a satisfying assignment, which the kernel re-substitutes
///   into the original constraints via `tpt_solver_check::lra::check_lra_model`. If Simplex fails to produce
///   a model the verdict degrades to `Inconclusive` rather than a wrong `Accept`.
pub fn solve_and_check_lra(constraints: &[LinConstraint], fuel: u64) -> (SolveResult, Outcome) {
    match fourier_motzkin_with_fuel(constraints, fuel) {
        Some(FmResult::Unsat(cert)) => {
            let verdict = check_farkas(constraints, &cert);
            (SolveResult::Unsat, verdict)
        }
        Some(FmResult::Sat) => match tpt_solver_core::lra::lra_model(constraints) {
            Some(Some(model)) => {
                let verdict = tpt_solver_check::lra::check_lra_model(constraints, &model);
                (SolveResult::Sat, verdict)
            }
            Some(None) => (SolveResult::Unsat, Outcome::Inconclusive),
            None => (SolveResult::Unknown, Outcome::Inconclusive),
        },
        None => (SolveResult::Unknown, Outcome::Inconclusive),
    }
}

/// Like [`solve_and_check_lra`], but also returns the [`FarkasCertificate`] on
/// UNSAT (`None` for SAT/Unknown) — used by `--emit-proof` and `--explain`. The
/// certificate's `multipliers`, aligned with `constraints`, are exactly the data
/// `--explain` projects onto an UNSAT core: any constraint with a nonzero
/// multiplier participates in the contradiction.
pub fn solve_and_check_lra_with_cert(
    constraints: &[LinConstraint],
    fuel: u64,
) -> (SolveResult, Outcome, Option<FarkasCertificate>) {
    match fourier_motzkin_with_fuel(constraints, fuel) {
        Some(FmResult::Unsat(cert)) => {
            let verdict = check_farkas(constraints, &cert);
            (SolveResult::Unsat, verdict, Some(cert))
        }
        Some(FmResult::Sat) => {
            let (claim, verdict) = solve_and_check_lra(constraints, fuel);
            (claim, verdict, None)
        }
        None => (SolveResult::Unknown, Outcome::Inconclusive, None),
    }
}

/// The checked result of the lazy DPLL(T) loop.
#[derive(Clone, Debug)]
pub struct DptCheck {
    /// The engine's claim.
    pub claim: SolveResult,
    /// The kernel's verdict on the claim and its witness.
    pub verdict: Outcome,
    /// On SAT: the Boolean values, indexed by variable minus one.
    pub bools: Option<Vec<bool>>,
    /// On SAT: the theory values, one per theory variable. In integer mode these are the
    /// split coordinates, and `dpllt::project` maps them back to the variables.
    pub values: Option<Vec<Rational>>,
    /// On UNSAT: the number of theory lemmas the loop learnt.
    pub lemmas: usize,
}

fn combine_verdicts(a: Outcome, b: Outcome) -> Outcome {
    match (a, b) {
        (Outcome::Reject, _) | (_, Outcome::Reject) => Outcome::Reject,
        (Outcome::Inconclusive, _) | (_, Outcome::Inconclusive) => Outcome::Inconclusive,
        _ => Outcome::Accept,
    }
}

/// Solve a lazy DPLL(T) problem and validate through the trusted kernel.
///
/// * **SAT**: the kernel checks every clause, each atom's literal at the returned
///   values, and integrality in integer mode ([`check_dpllt_sat`]).
/// * **UNSAT**: the kernel checks each theory lemma against its Farkas certificate
///   ([`check_theory_lemma`]). It then re-derives the refutation of the clauses plus
///   the lemmas as an LRAT proof with [`solve_and_check_cdcl`].
pub fn solve_and_check_dpllt(problem: &DptProblem, fuel: u64) -> DptCheck {
    match dpllt::solve(problem, fuel) {
        DptOutcome::Sat {
            bools,
            values,
            atoms,
        } => {
            let verdict =
                check_dpllt_sat(&atoms, problem.int_mode, &problem.clauses, &bools, &values);
            DptCheck {
                claim: SolveResult::Sat,
                verdict,
                bools: Some(bools),
                values: Some(values),
                lemmas: 0,
            }
        }
        DptOutcome::Unsat {
            lemmas,
            var_count,
            atoms,
            extra_clauses,
        } => {
            let mut verdict = Outcome::Accept;
            for lemma in &lemmas {
                let v = match &lemma.cert {
                    LemmaCert::Farkas(cert) => {
                        check_theory_lemma(&atoms, problem.int_mode, &lemma.clause, cert)
                    }
                    LemmaCert::Gomory(cert) => {
                        check_gomory_lemma(&atoms, problem.int_mode, &lemma.clause, cert)
                    }
                };
                verdict = combine_verdicts(verdict, v);
            }
            let mut clauses = problem.clauses.clone();
            clauses.extend(extra_clauses);
            clauses.extend(lemmas.iter().map(|l| l.clause.clone()));
            let all = Problem { var_count, clauses };
            let (claim, lrat) = solve_and_check_cdcl(&all, fuel);
            let refutation = if claim == SolveResult::Unsat {
                lrat
            } else {
                Outcome::Inconclusive
            };
            DptCheck {
                claim: SolveResult::Unsat,
                verdict: combine_verdicts(verdict, refutation),
                bools: None,
                values: None,
                lemmas: lemmas.len(),
            }
        }
        DptOutcome::Unknown => DptCheck {
            claim: SolveResult::Unknown,
            verdict: Outcome::Inconclusive,
            bools: None,
            values: None,
            lemmas: 0,
        },
    }
}

/// Solve a QF_BV problem (bit-blasting onto CDCL) and validate through the
/// trusted kernel.
///
/// * **UNSAT** — the kernel re-validates the CDCL proof over the shipped blast
///   via [`tpt_solver_check::bv::check_bv_unsat`].
/// * **SAT** — the decoded word model is re-evaluated against the original
///   assertions by [`tpt_solver_check::bv::check_bv_model`].
pub fn solve_and_check_bv(
    var_count: u32,
    assertions: &[tpt_solver_core::bv::BvAssertion],
    fuel: u64,
) -> (SolveResult, Outcome) {
    let (claim, verdict, _proof) = solve_and_check_bv_with_proof(var_count, assertions, fuel);
    (claim, verdict)
}

/// Like [`solve_and_check_bv`], but also returns the CDCL proof clauses (DRAT-style,
/// one `0`-terminated clause per entry, ending in the empty clause) for the
/// bit-blasted CNF on an UNSAT claim. The blasted CNF itself is not included, so
/// the proof is checkable against the bit-blast, not the original `.smt2`.
pub fn solve_and_check_bv_with_proof(
    var_count: u32,
    assertions: &[tpt_solver_core::bv::BvAssertion],
    fuel: u64,
) -> (SolveResult, Outcome, Option<Vec<Vec<i32>>>) {
    let c = solve_and_check_bv_certified(var_count, assertions, fuel);
    (c.claim, c.verdict, c.proof)
}

/// A checked QF_BV answer: the word-level model on SAT (one value per variable id),
/// the CDCL proof clauses on UNSAT (see [`solve_and_check_bv_with_proof`]).
#[derive(Clone, Debug)]
pub struct BvCertified {
    /// The engine's claim.
    pub claim: SolveResult,
    /// The kernel's verdict on `claim` and its witness.
    pub verdict: Outcome,
    /// Word value per variable id, present on a SAT claim.
    pub model: Option<Vec<u128>>,
    /// DRAT-style proof clauses for the bit-blast, present on an UNSAT claim.
    pub proof: Option<Vec<Vec<i32>>>,
}

/// One checked answer of an incremental bit-vector script.
#[derive(Clone, Debug)]
pub struct BvCheck {
    /// The engine's claim for this `check-sat`.
    pub claim: SolveResult,
    /// The kernel's verdict on `claim`.
    pub verdict: Outcome,
    /// Word value per variable id, present on a SAT claim.
    pub model: Option<Vec<u128>>,
}

/// Runs an incremental bit-vector script and checks every answer with the
/// kernel, in script order: one [`BvCheck`] per `check-sat`.
///
/// A SAT model is checked against the formulas in force at that check, and
/// the solver's UNSAT certificate is checked on the core of that check. Returns
/// `None` when a step is malformed or a check runs out of budget.
pub fn solve_bv_script(
    script: &crate::parsers::smtlib2::BvScript,
    fuel: u64,
) -> Option<Vec<BvCheck>> {
    use crate::parsers::smtlib2::BvStep;
    use tpt_solver_core::bv::{BvFormula, BvIncOutcome, IncrementalBv};

    let mut inc = IncrementalBv::new(script.var_count);
    // The formulas in force, mirrored from the steps: base level, then one list
    // per open scope.
    let mut base: Vec<BvFormula> = Vec::new();
    let mut scopes: Vec<Vec<BvFormula>> = Vec::new();
    let mut answers = Vec::new();
    for step in &script.steps {
        match step {
            BvStep::Push => {
                inc.push_scope();
                scopes.push(Vec::new());
            }
            BvStep::Pop => {
                if !inc.pop_scope() {
                    return None;
                }
                scopes.pop();
            }
            BvStep::Assert(f) => {
                inc.assert_formula(f.clone())?;
                match scopes.last_mut() {
                    Some(scope) => scope.push(f.clone()),
                    None => base.push(f.clone()),
                }
            }
            BvStep::Check(assumptions) => {
                let mut in_force: Vec<BvFormula> = base.clone();
                for scope in &scopes {
                    in_force.extend(scope.iter().cloned());
                }
                let answer = match inc.check(assumptions, fuel)? {
                    BvIncOutcome::Sat(model) => {
                        let mut all = in_force;
                        all.extend(assumptions.iter().cloned());
                        BvCheck {
                            claim: SolveResult::Sat,
                            verdict: tpt_solver_check::bv::check_bv_formula_model(
                                &all,
                                &model,
                                script.var_count,
                            ),
                            model: Some(model.values),
                        }
                    }
                    BvIncOutcome::Unsat { cert, .. } => BvCheck {
                        claim: SolveResult::Unsat,
                        verdict: tpt_solver_check::bv::check_bv_unsat(&cert),
                        model: None,
                    },
                };
                answers.push(answer);
            }
        }
    }
    Some(answers)
}

/// Like [`solve_and_check_bv`], returning the model or proof with the verdict.
pub fn solve_and_check_bv_certified(
    var_count: u32,
    assertions: &[tpt_solver_core::bv::BvAssertion],
    fuel: u64,
) -> BvCertified {
    match tpt_solver_core::bv::solve_bv(var_count, assertions, fuel) {
        Some(tpt_solver_core::bv::BvOutcome::Sat(model)) => {
            let verdict = tpt_solver_check::bv::check_bv_model(assertions, &model, var_count);
            BvCertified {
                claim: SolveResult::Sat,
                verdict,
                model: Some(model.values),
                proof: None,
            }
        }
        Some(tpt_solver_core::bv::BvOutcome::Unsat(cert)) => {
            let verdict = tpt_solver_check::bv::check_bv_unsat(&cert);
            BvCertified {
                claim: SolveResult::Unsat,
                verdict,
                model: None,
                proof: Some(cert.proof),
            }
        }
        None => BvCertified {
            claim: SolveResult::Unknown,
            verdict: Outcome::Inconclusive,
            model: None,
            proof: None,
        },
    }
}

/// Solve a QF_AX (array) problem and validate through the trusted kernel.
///
/// * **UNSAT** — the axiom-instance certificate is replayed by
///   [`tpt_solver_check::array::check_ax_unsat`].
/// * **SAT** — the concrete model is re-evaluated by
///   [`tpt_solver_check::array::check_array_model`].
pub fn solve_and_check_arrays(
    avar_count: u32,
    evar_count: u32,
    assertions: &[tpt_solver_core::array::ArrAssertion],
    fuel: u64,
) -> (SolveResult, Outcome) {
    match tpt_solver_core::array::solve_arrays(avar_count, evar_count, assertions, fuel) {
        Some(tpt_solver_core::array::AxOutcome::Sat(model)) => {
            let verdict = tpt_solver_check::array::check_array_model(
                assertions, &model, avar_count, evar_count,
            );
            (SolveResult::Sat, verdict)
        }
        Some(tpt_solver_core::array::AxOutcome::Unsat(cert)) => {
            let verdict = tpt_solver_check::array::check_ax_unsat(assertions, &cert);
            (SolveResult::Unsat, verdict)
        }
        None => (SolveResult::Unknown, Outcome::Inconclusive),
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;
    use tpt_solver_core::rational::Rational;

    #[test]
    fn sat_example() {
        let p = Problem {
            var_count: 2,
            clauses: vec![vec![1], vec![2]],
        };
        let (claim, verdict) = solve_and_check(&p, 1000);
        assert_eq!(claim, tpt_solver_core::engine::SolveResult::Sat);
        assert!(verdict.is_accept());
    }

    #[test]
    fn unsat_example() {
        let p = Problem {
            var_count: 1,
            clauses: vec![vec![1], vec![-1]],
        };
        let r = solve(&p, 1000);
        assert_eq!(r.outcome, tpt_solver_core::engine::SolveResult::Unsat);
    }

    #[test]
    fn cdcl_sat_accepts() {
        let p = Problem {
            var_count: 2,
            clauses: vec![vec![1], vec![2]],
        };
        let (claim, verdict) = solve_and_check_cdcl(&p, 1_000_000);
        assert_eq!(claim, SolveResult::Sat);
        assert!(verdict.is_accept());
    }

    #[test]
    fn cdcl_unsat_accepts() {
        // (x1 | x2) & (!x1 | x3) & (!x2 | x3) & (!x3)  -- unsatisfiable
        let p = Problem {
            var_count: 3,
            clauses: vec![vec![1, 2], vec![-1, 3], vec![-2, 3], vec![-3]],
        };
        let (claim, verdict) = solve_and_check_cdcl(&p, 1_000_000);
        assert_eq!(claim, SolveResult::Unsat);
        assert!(
            verdict.is_accept(),
            "checker should Accept the CDCL UNSAT proof"
        );
    }

    #[test]
    fn lra_unsat_certified() {
        // x >= 1  (=> -x <= -1)  and  x <= 0  => infeasible
        let cons = vec![
            LinConstraint {
                strict: false,
                coeffs: vec![Rational::from_i64(-1)],
                rhs: Rational::from_i64(-1),
            },
            LinConstraint {
                strict: false,
                coeffs: vec![Rational::from_i64(1)],
                rhs: Rational::from_i64(0),
            },
        ];
        let (claim, verdict) = solve_and_check_lra(&cons, 1_000_000);
        assert_eq!(claim, SolveResult::Unsat);
        assert!(
            verdict.is_accept(),
            "kernel should Accept the Farkas certificate"
        );
    }

    #[test]
    fn lra_sat_certified() {
        // 0 <= x <= 5, 0 <= y <= 5, x + y <= 8  => feasible
        let cons = vec![
            LinConstraint {
                strict: false,
                coeffs: vec![Rational::from_i64(1), Rational::from_i64(0)],
                rhs: Rational::from_i64(5),
            },
            LinConstraint {
                strict: false,
                coeffs: vec![Rational::from_i64(-1), Rational::from_i64(0)],
                rhs: Rational::from_i64(0),
            },
            LinConstraint {
                strict: false,
                coeffs: vec![Rational::from_i64(0), Rational::from_i64(1)],
                rhs: Rational::from_i64(5),
            },
            LinConstraint {
                strict: false,
                coeffs: vec![Rational::from_i64(0), Rational::from_i64(-1)],
                rhs: Rational::from_i64(0),
            },
            LinConstraint {
                strict: false,
                coeffs: vec![Rational::from_i64(1), Rational::from_i64(1)],
                rhs: Rational::from_i64(8),
            },
        ];
        let (claim, verdict) = solve_and_check_lra(&cons, 1_000_000);
        assert_eq!(claim, SolveResult::Sat);
        assert!(
            verdict.is_accept(),
            "kernel should Accept the Simplex model"
        );
    }

    #[test]
    fn bv_unsat_certified() {
        use tpt_solver_core::bv::{BvAssertion, BvTerm};
        // x ^ ~x == 0 at width 4 is unsatisfiable.
        let x = BvTerm::var(0, 4).unwrap();
        let taut = BvTerm::xor(x.clone(), BvTerm::not(x).unwrap()).unwrap();
        let zero = BvTerm::constant(4, 0).unwrap();
        let asserts = vec![BvAssertion::Eq(taut, zero)];
        let (claim, verdict) = solve_and_check_bv(1, &asserts, 1_000_000);
        assert_eq!(claim, SolveResult::Unsat);
        assert!(
            verdict.is_accept(),
            "kernel should Accept the LRAT proof over the blast"
        );
    }

    #[test]
    fn bv_sat_certified() {
        use tpt_solver_core::bv::{BvAssertion, BvTerm};
        // x + 1 == 0 at width 4 forces x = 15.
        let t = BvTerm::add(BvTerm::var(0, 4).unwrap(), BvTerm::constant(4, 1).unwrap()).unwrap();
        let zero = BvTerm::constant(4, 0).unwrap();
        let asserts = vec![BvAssertion::Eq(t, zero)];
        let (claim, verdict) = solve_and_check_bv(1, &asserts, 1_000_000);
        assert_eq!(claim, SolveResult::Sat);
        assert!(
            verdict.is_accept(),
            "kernel should Accept the decoded BV model"
        );
    }

    #[test]
    fn array_unsat_certified() {
        use tpt_solver_core::array::{ArrAssertion, ArrayExpr, ElemExpr};
        let sel = ElemExpr::select(
            ArrayExpr::store(ArrayExpr::avar(0), ElemExpr::var(0), ElemExpr::konst(5)),
            ElemExpr::var(0),
        );
        let asserts = vec![ArrAssertion::ElemsEqual(sel, ElemExpr::konst(7))];
        let (claim, verdict) = solve_and_check_arrays(1, 1, &asserts, 100_000);
        assert_eq!(claim, SolveResult::Unsat);
        assert!(
            verdict.is_accept(),
            "kernel should Accept the axiom-instance certificate"
        );
    }

    #[test]
    fn array_sat_certified() {
        use tpt_solver_core::array::{ArrAssertion, ArrayExpr, ElemExpr};
        let sel = ElemExpr::select(
            ArrayExpr::store(ArrayExpr::avar(0), ElemExpr::konst(3), ElemExpr::konst(9)),
            ElemExpr::konst(3),
        );
        let asserts = vec![ArrAssertion::ElemsEqual(sel, ElemExpr::konst(9))];
        let (claim, verdict) = solve_and_check_arrays(1, 0, &asserts, 100_000);
        assert_eq!(claim, SolveResult::Sat);
        assert!(
            verdict.is_accept(),
            "kernel should Accept the concrete array model"
        );
    }
}
