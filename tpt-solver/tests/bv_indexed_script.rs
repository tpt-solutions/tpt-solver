//! Indexed bit-vector operators from SMT-LIB text (`rotate_left`,
//! `rotate_right`, `zero_extend`, `sign_extend`), through the parser and the
//! certified BV path. Each answer is checked by the kernel.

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
fn rotations_follow_smt_lib_including_amounts_past_the_width() {
    // x = #x9 = 1001 at width 4.
    let src = "
(set-logic QF_BV)
(declare-fun x () (_ BitVec 4))
(assert (= x #x9))
(assert (= ((_ rotate_left 1) x) #x3))
(check-sat)
(assert (= ((_ rotate_right 1) x) #xc))
(check-sat)
(assert (= ((_ rotate_left 5) x) #x3))
(check-sat)
(assert (= ((_ rotate_left 5) x) #x9))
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
fn extensions_copy_or_fill_the_high_bits() {
    let src = "
(set-logic QF_BV)
(declare-fun x () (_ BitVec 4))
(assert (= x #x9))
(assert (= ((_ zero_extend 4) x) #x09))
(check-sat)
(assert (= ((_ sign_extend 4) x) #xf9))
(check-sat)
(assert (= ((_ sign_extend 4) x) #x09))
(check-sat)
";
    assert_eq!(
        claims(src),
        [SolveResult::Sat, SolveResult::Sat, SolveResult::Unsat]
    );
}
