//! `bvsdiv`, `bvsrem` and `bvsmod` from SMT-LIB text, through the parser and
//! the certified BV path. Each answer is checked by the kernel inside
//! `solve_and_check_bv`.

use tpt_solver::parsers::smtlib2::parse_script;
use tpt_solver::reference::solve_bv_script;
use tpt_solver_core::engine::SolveResult;

const FUEL: u64 = 10_000_000;

fn claims(src: &str) -> Vec<SolveResult> {
    let script = parse_script(src).expect("parses");
    let bv = script.to_bv_incremental().expect("lowers");
    solve_bv_script(&bv, FUEL)
        .expect("every check is decided and certified")
        .iter()
        .map(|a| a.claim)
        .collect()
}

#[test]
fn signed_division_family_answers_match_smt_lib() {
    // At width 4, -7 is #x9. Then -7 / 2 = -3 (#xd), -7 rem 2 = -1 (#xf) and
    // -7 mod 2 = 1 (#x1).
    let src = "
(set-logic QF_BV)
(declare-fun x () (_ BitVec 4))
(assert (= x #x9))
(assert (= (bvsdiv x #x2) #xd))
(check-sat)
(assert (= (bvsrem x #x2) #xf))
(check-sat)
(assert (= (bvsmod x #x2) #x1))
(check-sat)
(assert (= (bvsmod x #x2) #x2))
(check-sat)
";
    assert_eq!(
        claims(src),
        [
            SolveResult::Sat,
            SolveResult::Sat,
            SolveResult::Sat,
            SolveResult::Unsat
        ]
    );
}

#[test]
fn signed_division_by_zero_follows_smt_lib() {
    let src = "
(set-logic QF_BV)
(declare-fun x () (_ BitVec 4))
(assert (= x #x9))
(assert (= (bvsdiv x #x0) #x1))
(check-sat)
(assert (= (bvsrem x #x0) #x9))
(check-sat)
(assert (= (bvsmod x #x0) #x9))
(check-sat)
";
    assert_eq!(
        claims(src),
        [SolveResult::Sat, SolveResult::Sat, SolveResult::Sat]
    );
}
