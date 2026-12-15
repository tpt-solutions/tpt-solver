//! Scripts with several `check-sat` commands: one checked report per query.

use tpt_solver::api::{self, Format, Options};
use tpt_solver_check::outcome::Outcome;
use tpt_solver_core::engine::SolveResult;

fn claims(src: &str) -> Vec<(SolveResult, bool)> {
    api::solve_str_each(src, Format::SmtLib2, &Options::default())
        .expect("the script is supported")
        .iter()
        .map(|r| (r.claim, r.verdict == Outcome::Accept))
        .collect()
}

#[test]
fn each_integer_query_is_answered_with_its_own_assertions() {
    // x > 3: SAT. Then x < 2 in a pushed scope: UNSAT. After the pop: SAT again.
    let src = "(set-logic QF_LIA)(declare-fun x () Int)(assert (> x 3))(check-sat)\
               (push 1)(assert (< x 2))(check-sat)(pop 1)(check-sat)";
    assert_eq!(
        claims(src),
        vec![
            (SolveResult::Sat, true),
            (SolveResult::Unsat, true),
            (SolveResult::Sat, true),
        ]
    );
}

#[test]
fn bit_vector_queries_accept_bvugt() {
    let src = "(set-logic QF_BV)(declare-fun a () (_ BitVec 8))\
               (assert (bvult a #x10))(check-sat)(assert (bvugt a #x20))(check-sat)";
    assert_eq!(
        claims(src),
        vec![(SolveResult::Sat, true), (SolveResult::Unsat, true)]
    );
}

#[test]
fn a_single_query_gives_one_report() {
    let src = "(set-logic QF_LIA)(declare-fun x () Int)(assert (> x 3))(check-sat)";
    assert_eq!(claims(src), vec![(SolveResult::Sat, true)]);
}

#[test]
fn bit_vector_less_or_equal_queries_are_answered() {
    // a <= 16 and a >= 32 (unsigned): UNSAT. a <= 16 alone: SAT.
    let src = "(set-logic QF_BV)(declare-fun a () (_ BitVec 8))\
               (assert (bvule a #x10))(check-sat)(assert (bvuge a #x20))(check-sat)";
    assert_eq!(
        claims(src),
        vec![(SolveResult::Sat, true), (SolveResult::Unsat, true)]
    );
    // Signed: a <=s -1 is SAT, and adding a >=s 0 makes it UNSAT.
    let signed = "(set-logic QF_BV)(declare-fun a () (_ BitVec 8))\
                  (assert (bvsle a #xff))(check-sat)(assert (bvsge a #x00))(check-sat)";
    assert_eq!(
        claims(signed),
        vec![(SolveResult::Sat, true), (SolveResult::Unsat, true)]
    );
}
