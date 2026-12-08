//! The incremental SAT solver against the one-shot solver.
//!
//! A random sequence of clause additions and solves runs on one
//! [`IncrementalSat`]. Each answer is checked against [`solve_cnf`] on the same
//! clauses with the assumptions as unit clauses:
//!
//! - a `Sat` model satisfies every clause and every assumption;
//! - an `Unsat` answer has a failed set that is a subset of the assumptions,
//!   and the one-shot solver confirms that the clauses with the failed set
//!   are unsatisfiable;
//! - whenever the one-shot solver finds the problem satisfiable, so does the
//!   incremental one.

use tpt_solver_core::engine::SolveResult;
use tpt_solver_core::sat::{solve_cnf, IncrementalSat};

/// A fixed xorshift stream, so a failure is reproducible.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

const FUEL: u64 = 10_000_000;

/// A random literal over variables `1..=n`.
fn literal(rng: &mut Rng, n: u32) -> i32 {
    let v = 1 + rng.below(u64::from(n)) as i32;
    if rng.below(2) == 0 {
        v
    } else {
        -v
    }
}

fn clause(rng: &mut Rng, n: u32) -> Vec<i32> {
    let len = 1 + rng.below(3) as usize;
    (0..len).map(|_| literal(rng, n)).collect()
}

/// Whether `model` satisfies `lits`, where `model[v]` is variable `v + 1`.
fn satisfies(model: &[bool], lits: &[i32]) -> bool {
    lits.iter()
        .any(|&l| model[(l.unsigned_abs() as usize) - 1] == (l > 0))
}

/// The one-shot answer on `clauses` plus `units`.
fn one_shot(n: u32, clauses: &[Vec<i32>], units: &[i32]) -> SolveResult {
    let mut all = clauses.to_vec();
    all.extend(units.iter().map(|&u| vec![u]));
    solve_cnf(n, &all, FUEL).result
}

#[test]
fn incremental_answers_agree_with_one_shot_solves() {
    let mut sat_answers = 0;
    let mut unsat_answers = 0;
    let mut failed_nonempty = 0;
    for seed in 1..=200u64 {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15 ^ seed.wrapping_mul(0xD1B5_4A32_D192_ED03));
        let n = 2 + rng.below(6) as u32;
        let mut inc = IncrementalSat::new(n);
        let mut clauses: Vec<Vec<i32>> = Vec::new();
        for _round in 0..6 {
            for _ in 0..rng.below(4) {
                let c = clause(&mut rng, n);
                clauses.push(c.clone());
                inc.add_clause(&c);
            }
            let assumptions: Vec<i32> = (0..rng.below(4)).map(|_| literal(&mut rng, n)).collect();
            let answer = inc.solve_assuming(&assumptions, FUEL);
            let reference = one_shot(n, &clauses, &assumptions);
            assert_eq!(
                answer.result, reference,
                "seed {seed}: clauses {clauses:?} under {assumptions:?}"
            );
            match answer.result {
                SolveResult::Sat => {
                    sat_answers += 1;
                    let model = answer.model.expect("a Sat answer has a model");
                    for c in &clauses {
                        assert!(satisfies(&model, c), "seed {seed}: model violates {c:?}");
                    }
                    for a in &assumptions {
                        assert!(satisfies(&model, &[*a]), "seed {seed}: model misses {a}");
                    }
                }
                SolveResult::Unsat => {
                    unsat_answers += 1;
                    assert!(
                        answer.failed.iter().all(|f| assumptions.contains(f)),
                        "seed {seed}: failed {:?} is not a subset of {assumptions:?}",
                        answer.failed
                    );
                    if !answer.failed.is_empty() {
                        failed_nonempty += 1;
                    }
                    assert_eq!(
                        one_shot(n, &clauses, &answer.failed),
                        SolveResult::Unsat,
                        "seed {seed}: the failed set {:?} is not a core",
                        answer.failed
                    );
                }
                SolveResult::Unknown => panic!("seed {seed}: the budget should suffice"),
            }
        }
    }
    eprintln!(
        "incremental: {sat_answers} sat, {unsat_answers} unsat ({failed_nonempty} with a failed assumption)"
    );
    assert!(sat_answers > 0 && unsat_answers > 0);
    assert!(failed_nonempty > 0, "no assumption failure was generated");
}

#[test]
fn an_assumption_that_contradicts_a_unit_fails_alone() {
    let mut inc = IncrementalSat::new(2);
    assert!(inc.add_clause(&[1]));
    let answer = inc.solve_assuming(&[-1], FUEL);
    assert_eq!(answer.result, SolveResult::Unsat);
    assert_eq!(answer.failed, vec![-1]);
    // The clauses alone are still satisfiable, so the next query succeeds.
    let answer = inc.solve_assuming(&[2], FUEL);
    assert_eq!(answer.result, SolveResult::Sat);
}

#[test]
fn a_contradiction_in_the_clauses_is_permanent() {
    let mut inc = IncrementalSat::new(1);
    inc.add_clause(&[1]);
    let added = inc.add_clause(&[-1]);
    assert!(!added);
    let answer = inc.solve_assuming(&[], FUEL);
    assert_eq!(answer.result, SolveResult::Unsat);
    assert!(answer.failed.is_empty());
}
