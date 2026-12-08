//! SMT-LIB `push`, `pop` and `check-sat` over QF_BV, answered incrementally.
//!
//! Each `check-sat` is answered with the assertions in force at that point,
//! and each answer is checked by the kernel inside `solve_bv_script`.

use tpt_solver::parsers::smtlib2::{parse_script, SmtError};
use tpt_solver::reference::solve_bv_script;
use tpt_solver_core::engine::SolveResult;

const FUEL: u64 = 10_000_000;

#[test]
fn each_check_sees_the_scopes_in_force_at_that_point() {
    let src = "
(set-logic QF_BV)
(declare-fun x () (_ BitVec 4))
(assert (= x #x3))
(push 1)
(assert (= x #x5))
(check-sat)
(pop 1)
(check-sat)
(check-sat-assuming ((= x #x4)))
(check-sat)
";
    let script = parse_script(src).expect("parses");
    assert_eq!(script.check_count(), 4);
    let bv = script.to_bv_incremental().expect("lowers");
    let answers = solve_bv_script(&bv, FUEL).expect("every check is decided and certified");
    let claims: Vec<SolveResult> = answers.iter().map(|a| a.claim).collect();
    assert_eq!(
        claims,
        [
            SolveResult::Unsat,
            SolveResult::Sat,
            SolveResult::Unsat,
            SolveResult::Sat
        ]
    );
    // The model after the pop has x = 3, and that is the only value left.
    assert_eq!(answers[1].model.as_deref(), Some(&[3u128][..]));
    assert!(answers.iter().all(|a| a.verdict.is_accept()), "{answers:?}");
}

#[test]
fn popped_declarations_and_assertions_are_gone() {
    let src = "
(set-logic QF_BV)
(push)
(declare-fun y () (_ BitVec 2))
(assert (= y #b11))
(pop)
(check-sat)
";
    let script = parse_script(src).expect("parses");
    let single = script.at_check(0).expect("one check");
    // After the pop, the assertion is gone, and so is the symbol.
    assert_eq!(single.assert_count(), 0);
    assert_eq!(single.decl_count(), 0);
}

#[test]
fn a_check_answers_with_the_state_at_its_own_point() {
    // The assertion after the check-sat must not change its answer.
    let src = "
(set-logic QF_BV)
(declare-fun x () (_ BitVec 2))
(assert (= x #b01))
(check-sat)
(assert (= x #b10))
";
    let script = parse_script(src).expect("parses");
    let at = script.at_check(0).expect("the check exists");
    // Only the assertion before the check is in force at that check.
    assert_eq!(at.assert_count(), 1);
    assert_eq!(script.assert_count(), 2);
}

#[test]
fn pop_without_a_push_is_an_error() {
    let err = parse_script("(declare-fun x () (_ BitVec 1))\n(pop 1)\n").unwrap_err();
    assert!(matches!(err, SmtError::Parse(_)), "{err:?}");
}

#[test]
fn a_redeclaration_at_another_width_is_rejected_by_the_incremental_lowering() {
    let src = "
(declare-fun x () (_ BitVec 4))
(push)
(pop)
(declare-fun x () (_ BitVec 8))
(check-sat)
";
    let script = parse_script(src).expect("parses");
    // The one-shot path sees only the final declarations, so it is fine.
    assert!(script.at_check(0).is_some());
    // The incremental lowering sees both declarations, and refuses.
    assert!(matches!(
        script.to_bv_incremental(),
        Err(SmtError::Unsupported(_))
    ));
}
