//! The unsigned division, remainder and signed comparison circuits, checked
//! against the SMT-LIB semantics on every pair of constants at small widths.
//!
//! Each circuit is blasted and solved. The right value must be satisfiable,
//! and a different value must be unsatisfiable. A wrong circuit would fail one
//! of the two.

use tpt_solver_core::bv::{solve_bv, BvAssertion, BvOutcome, BvTerm};

fn konst(width: u8, value: u128) -> BvTerm {
    BvTerm::constant(width, value).expect("width in range")
}

/// Whether the assertion is satisfiable, with the solver's fuel generous
/// enough that the tiny instances always finish.
fn sat(assertion: BvAssertion) -> bool {
    match solve_bv(0, &[assertion], 50_000_000) {
        Some(BvOutcome::Sat(_)) => true,
        Some(BvOutcome::Unsat(_)) => false,
        None => panic!("the solver rejected a well-formed problem"),
    }
}

fn is(term: BvTerm, value: u128, width: u8) -> BvAssertion {
    BvAssertion::eq(term, konst(width, value)).expect("same width")
}

#[test]
fn division_and_remainder_agree_with_smt_lib_on_every_pair() {
    for width in 1..=4u8 {
        let max = (1u128 << width) - 1;
        for a in 0..=max {
            for b in 0..=max {
                // SMT-LIB: a zero divisor gives an all-ones quotient and the
                // dividend as remainder.
                let q = if b == 0 { max } else { a / b };
                let r = if b == 0 { a } else { a % b };
                let udiv = || BvTerm::udiv(konst(width, a), konst(width, b)).expect("width");
                let urem = || BvTerm::urem(konst(width, a), konst(width, b)).expect("width");
                assert!(sat(is(udiv(), q, width)), "bvudiv {a} {b} at width {width}");
                assert!(sat(is(urem(), r, width)), "bvurem {a} {b} at width {width}");
                assert!(
                    !sat(is(udiv(), q ^ 1, width)),
                    "bvudiv {a} {b} at width {width} gave a wrong value"
                );
                assert!(
                    !sat(is(urem(), r ^ 1, width)),
                    "bvurem {a} {b} at width {width} gave a wrong value"
                );
            }
        }
    }
}

#[test]
fn signed_less_than_agrees_with_two_complement_order_on_every_pair() {
    for width in 1..=4u8 {
        let max = (1u128 << width) - 1;
        let signed = |raw: u128| -> i128 {
            let w = u32::from(width);
            if ((raw >> (w - 1)) & 1) == 0 {
                raw as i128
            } else {
                raw as i128 - (1i128 << w)
            }
        };
        for a in 0..=max {
            for b in 0..=max {
                let holds = signed(a) < signed(b);
                let assertion = BvAssertion::slt(konst(width, a), konst(width, b)).expect("width");
                assert_eq!(
                    sat(assertion),
                    holds,
                    "bvslt {a} {b} at width {width}: signed {} < {}",
                    signed(a),
                    signed(b)
                );
            }
        }
    }
}

#[test]
fn division_with_a_variable_dividend_finds_the_quotient() {
    // At width 4, x / 3 == 5 has exactly one solution, x = 15.
    let x = BvTerm::var(0, 4).expect("width");
    let q = BvTerm::udiv(x, konst(4, 3)).expect("width");
    let outcome = solve_bv(
        1,
        &[BvAssertion::eq(q, konst(4, 5)).expect("width")],
        50_000_000,
    );
    match outcome {
        Some(BvOutcome::Sat(model)) => {
            let value = model.values[0];
            assert_eq!(
                value / 3,
                5,
                "the model must satisfy x / 3 == 5, got {value}"
            );
        }
        other => panic!("expected a model, got {other:?}"),
    }
}
