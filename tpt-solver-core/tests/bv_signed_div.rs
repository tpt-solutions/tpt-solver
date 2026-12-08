//! The signed division, remainder and modulus builders in `bv_ops`, checked
//! against the SMT-LIB semantics on every pair of constants at small widths.
//!
//! Each circuit is blasted and solved. The expected value must be
//! satisfiable, and a different value must be unsatisfiable.

use tpt_solver_core::bv::{solve_bv, BvAssertion, BvOutcome, BvTerm};
use tpt_solver_core::bv_ops::{sdiv, smod, srem};

fn konst(width: u8, value: u128) -> BvTerm {
    BvTerm::constant(width, value).expect("width in range")
}

fn sat(assertion: BvAssertion) -> bool {
    match solve_bv(0, &[assertion], 50_000_000) {
        Some(BvOutcome::Sat(_)) => true,
        Some(BvOutcome::Unsat(_)) => false,
        None => panic!("the solver rejected a well-formed problem"),
    }
}

/// The two's-complement value of the `width`-bit pattern `raw`.
fn signed(raw: u128, width: u8) -> i128 {
    let w = u32::from(width);
    if ((raw >> (w - 1)) & 1) == 0 {
        raw as i128
    } else {
        raw as i128 - (1i128 << w)
    }
}

/// `value` as a `width`-bit pattern.
fn pattern(value: i128, width: u8) -> u128 {
    (value as u128) & ((1u128 << width) - 1)
}

/// SMT-LIB `bvsdiv`: truncating quotient, with the zero-divisor convention.
fn ref_sdiv(a: i128, b: i128) -> i128 {
    if b == 0 {
        if a < 0 {
            1
        } else {
            -1
        }
    } else {
        a / b
    }
}

/// SMT-LIB `bvsrem`: remainder with the sign of the dividend.
fn ref_srem(a: i128, b: i128) -> i128 {
    if b == 0 {
        a
    } else {
        a % b
    }
}

/// SMT-LIB `bvsmod`: remainder with the sign of the divisor.
fn ref_smod(a: i128, b: i128) -> i128 {
    if b == 0 {
        return a;
    }
    let r = a % b;
    if r != 0 && ((r < 0) != (b < 0)) {
        r + b
    } else {
        r
    }
}

fn check_op(
    name: &str,
    build: fn(BvTerm, BvTerm) -> Option<BvTerm>,
    reference: fn(i128, i128) -> i128,
) {
    for width in 1..=4u8 {
        let max = (1u128 << width) - 1;
        for a in 0..=max {
            for b in 0..=max {
                let (sa, sb) = (signed(a, width), signed(b, width));
                let expected = pattern(reference(sa, sb), width);
                let term = || build(konst(width, a), konst(width, b)).expect("width");
                let is = |value: u128| BvAssertion::eq(term(), konst(width, value)).expect("width");
                assert!(
                    sat(is(expected)),
                    "{name} {sa} {sb} at width {width}: expected {expected:#b}"
                );
                assert!(
                    !sat(is(expected ^ 1)),
                    "{name} {sa} {sb} at width {width} gave a wrong value"
                );
            }
        }
    }
}

#[test]
fn signed_division_agrees_with_smt_lib_on_every_pair() {
    check_op("bvsdiv", sdiv, ref_sdiv);
}

#[test]
fn signed_remainder_agrees_with_smt_lib_on_every_pair() {
    check_op("bvsrem", srem, ref_srem);
}

#[test]
fn signed_modulus_agrees_with_smt_lib_on_every_pair() {
    check_op("bvsmod", smod, ref_smod);
}

#[test]
fn signed_division_at_the_most_negative_value_wraps_as_smt_lib() {
    // bvsdiv MIN -1 == MIN at width 8 (the quotient overflows and wraps).
    let min = konst(8, 0x80);
    let minus_one = konst(8, 0xff);
    let q = sdiv(min, minus_one).expect("width");
    assert!(sat(
        BvAssertion::eq(q.clone(), konst(8, 0x80)).expect("width")
    ));
    assert!(!sat(BvAssertion::eq(q, konst(8, 0x7f)).expect("width")));
}
