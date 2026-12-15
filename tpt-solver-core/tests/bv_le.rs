//! The `<=` assertions agree with the values they denote, on every pair of
//! width-3 values, unsigned and signed.

use tpt_solver_core::bv::{solve_bv, BvAssertion, BvOutcome, BvTerm};

fn x() -> BvTerm {
    BvTerm::var(0, 3).expect("a 3-bit variable")
}

fn k(val: u128) -> BvTerm {
    BvTerm::constant(3, val).expect("a 3-bit constant")
}

/// Is `x = a` together with `assertion(x, b)` satisfiable?
fn sat_with(a: u128, b: u128, make: fn(BvTerm, BvTerm) -> Option<BvAssertion>) -> bool {
    let pin = BvAssertion::eq(x(), k(a)).expect("width matches");
    let cmp = make(x(), k(b)).expect("width matches");
    match solve_bv(1, &[pin, cmp], 1_000_000) {
        Some(BvOutcome::Sat(_)) => true,
        Some(BvOutcome::Unsat(_)) => false,
        None => panic!("the solver gave no answer for a = {a}, b = {b}"),
    }
}

/// The signed value of a 3-bit pattern.
fn signed(raw: u128) -> i128 {
    if raw >= 4 {
        raw as i128 - 8
    } else {
        raw as i128
    }
}

#[test]
fn unsigned_le_matches_the_values() {
    for a in 0..8u128 {
        for b in 0..8u128 {
            assert_eq!(sat_with(a, b, BvAssertion::ule), a <= b, "x={a} <= {b}");
        }
    }
}

#[test]
fn signed_le_matches_the_values() {
    for a in 0..8u128 {
        for b in 0..8u128 {
            assert_eq!(
                sat_with(a, b, BvAssertion::sle),
                signed(a) <= signed(b),
                "x={a} <=s {b}"
            );
        }
    }
}
