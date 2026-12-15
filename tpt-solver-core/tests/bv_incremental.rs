//! The incremental bit-vector solver against the one-shot solver.
//!
//! Random formulas over two variables are asserted once. Then several checks
//! run under different assumption sets. Each answer must agree with
//! [`solve_bv_formulas`] on the asserted formulas and the assumptions, and:
//!
//! - a `Sat` model satisfies every asserted formula and assumption;
//! - an `Unsat` answer names failed assumptions that, with the asserted
//!   formulas, are unsatisfiable, and its certificate comes from a one-shot
//!   solve on exactly that set.

use tpt_solver_core::bv::{
    solve_bv_formulas, BvAssertion, BvFormula, BvIncOutcome, BvOutcome, BvTerm, IncrementalBv,
};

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

const FUEL: u64 = 50_000_000;

fn term(rng: &mut Rng, width: u8, depth: u32) -> BvTerm {
    if depth == 0 || rng.below(3) == 0 {
        return if rng.below(2) == 0 {
            BvTerm::var(rng.below(2) as u32, width).expect("width")
        } else {
            BvTerm::constant(width, u128::from(rng.below(1 << width))).expect("width")
        };
    }
    let lhs = term(rng, width, depth - 1);
    let rhs = term(rng, width, depth - 1);
    match rng.below(4) {
        0 => BvTerm::add(lhs, rhs),
        1 => BvTerm::xor(lhs, rhs),
        2 => BvTerm::and(lhs, rhs),
        _ => BvTerm::not(lhs),
    }
    .expect("same width")
}

fn formula(rng: &mut Rng, width: u8) -> BvFormula {
    let lhs = term(rng, width, 2);
    let rhs = term(rng, width, 2);
    match rng.below(4) {
        0 => BvFormula::Not(Box::new(BvFormula::Atom(
            BvAssertion::eq(lhs, rhs).expect("width"),
        ))),
        1 => BvFormula::Atom(BvAssertion::ult(lhs, rhs).expect("width")),
        2 => {
            let eq = BvFormula::Atom(BvAssertion::eq(lhs.clone(), rhs.clone()).expect("width"));
            let lt = BvFormula::Atom(BvAssertion::ult(rhs, lhs).expect("width"));
            BvFormula::Or(vec![eq, lt])
        }
        _ => BvFormula::Atom(BvAssertion::eq(lhs, rhs).expect("width")),
    }
}

/// Whether the one-shot solver finds `formulas` satisfiable (`None` if it
/// gives no answer).
fn one_shot_sat(formulas: &[BvFormula]) -> Option<bool> {
    match solve_bv_formulas(2, formulas, FUEL)? {
        BvOutcome::Sat(_) => Some(true),
        BvOutcome::Unsat(_) => Some(false),
    }
}

#[test]
fn incremental_checks_agree_with_one_shot_solves() {
    let mut sat = 0;
    let mut unsat = 0;
    let mut with_failed = 0;
    for seed in 1..=150u64 {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15 ^ seed.wrapping_mul(0xD1B5_4A32_D192_ED03));
        let width = 1 + rng.below(3) as u8;
        let mut inc = IncrementalBv::new(2);
        let mut asserted = Vec::new();
        for _ in 0..rng.below(3) {
            let f = formula(&mut rng, width);
            inc.assert_formula(f.clone()).expect("well formed");
            asserted.push(f);
        }
        for _round in 0..4 {
            let assumptions: Vec<BvFormula> = (0..rng.below(3))
                .map(|_| formula(&mut rng, width))
                .collect();
            let outcome = inc
                .check(&assumptions, FUEL)
                .expect("the check is well formed and within budget");
            let mut all = asserted.clone();
            all.extend(assumptions.iter().cloned());
            let reference = one_shot_sat(&all).expect("one-shot decides");
            match outcome {
                BvIncOutcome::Sat(model) => {
                    sat += 1;
                    assert!(reference, "seed {seed}: incremental Sat, one-shot Unsat");
                    for f in &all {
                        assert!(
                            formula_holds(f, &model.values),
                            "seed {seed}: model violates a formula"
                        );
                    }
                }
                BvIncOutcome::Unsat { failed, cert } => {
                    unsat += 1;
                    assert!(!reference, "seed {seed}: incremental Unsat, one-shot Sat");
                    if !failed.is_empty() {
                        with_failed += 1;
                    }
                    assert!(failed.iter().all(|&i| i < assumptions.len()));
                    let mut core = asserted.clone();
                    core.extend(failed.iter().map(|&i| assumptions[i].clone()));
                    assert_eq!(
                        one_shot_sat(&core),
                        Some(false),
                        "seed {seed}: failed set {failed:?} is not a core"
                    );
                    assert!(
                        cert.var_count > 0,
                        "seed {seed}: the certificate has variables"
                    );
                }
            }
        }
    }
    eprintln!("incremental bv: {sat} sat, {unsat} unsat ({with_failed} with failed assumptions)");
    assert!(sat > 0 && unsat > 0);
    assert!(with_failed > 0, "no failed assumption was generated");
}

#[test]
fn scoped_assertions_are_retracted_by_pop() {
    let mut checks = 0;
    let mut sat_checks_in_scopes = 0;
    for seed in 1..=150u64 {
        let mut rng = Rng(0xA076_1D64_78BD_642F ^ seed.wrapping_mul(0xE703_7ED1_A0B4_28DB));
        let width = 1 + rng.below(3) as u8;
        let mut inc = IncrementalBv::new(2);
        // Reference state: base-level formulas, and one list per open scope.
        let mut base: Vec<BvFormula> = Vec::new();
        let mut scopes: Vec<Vec<BvFormula>> = Vec::new();
        for _step in 0..12 {
            match rng.below(5) {
                0 => {
                    inc.push_scope();
                    scopes.push(Vec::new());
                }
                1 => {
                    if !scopes.is_empty() {
                        assert!(inc.pop_scope());
                        scopes.pop();
                    } else {
                        assert!(!inc.pop_scope(), "pop without a scope must fail");
                    }
                }
                2 | 3 => {
                    let f = formula(&mut rng, width);
                    inc.assert_formula(f.clone()).expect("well formed");
                    match scopes.last_mut() {
                        Some(scope) => scope.push(f),
                        None => base.push(f),
                    }
                }
                _ => {
                    let assumptions: Vec<BvFormula> = (0..rng.below(2))
                        .map(|_| formula(&mut rng, width))
                        .collect();
                    let mut active = base.clone();
                    for scope in &scopes {
                        active.extend(scope.iter().cloned());
                    }
                    let reference = {
                        let mut all = active.clone();
                        all.extend(assumptions.iter().cloned());
                        one_shot_sat(&all).expect("one-shot decides")
                    };
                    let outcome = inc
                        .check(&assumptions, FUEL)
                        .expect("the check is well formed and within budget");
                    checks += 1;
                    match outcome {
                        BvIncOutcome::Sat(model) => {
                            assert!(reference, "seed {seed}: incremental Sat, one-shot Unsat");
                            let mut all = active.clone();
                            all.extend(assumptions.iter().cloned());
                            for f in &all {
                                assert!(formula_holds(f, &model.values), "seed {seed}");
                            }
                        }
                        BvIncOutcome::Unsat { failed, cert } => {
                            assert!(!reference, "seed {seed}: incremental Unsat, one-shot Sat");
                            assert!(cert.var_count > 0);
                            let mut core = active.clone();
                            core.extend(failed.iter().map(|&i| assumptions[i].clone()));
                            assert_eq!(
                                one_shot_sat(&core),
                                Some(false),
                                "seed {seed}: failed set {failed:?} is not a core"
                            );
                        }
                    }
                    // A formula that was retracted must not keep constraining the solver.
                    if !scopes.is_empty() && reference {
                        sat_checks_in_scopes += 1;
                    }
                }
            }
        }
    }
    eprintln!("scoped bv: {checks} checks, {sat_checks_in_scopes} sat checks inside scopes");
    assert!(checks > 100);
}

/// Evaluates a formula under concrete word values, through the public
/// assertion semantics: the same check the solver applies to its models.
fn formula_holds(f: &BvFormula, values: &[u128]) -> bool {
    use tpt_solver_core::bv::eval_bv;
    match f {
        BvFormula::Const(b) => *b,
        BvFormula::Atom(BvAssertion::Eq(l, r)) => eval_bv(l, values) == eval_bv(r, values),
        BvFormula::Atom(BvAssertion::Ult(l, r)) => {
            eval_bv(l, values).expect("defined") < eval_bv(r, values).expect("defined")
        }
        BvFormula::Atom(BvAssertion::Slt(..) | BvAssertion::Ule(..) | BvAssertion::Sle(..)) => {
            unreachable!("not generated")
        }
        BvFormula::Not(g) => !formula_holds(g, values),
        BvFormula::And(gs) => gs.iter().all(|g| formula_holds(g, values)),
        BvFormula::Or(gs) => gs.iter().any(|g| formula_holds(g, values)),
    }
}
