//! The variable shifts and the derived operations (rotates, extensions and
//! overflow predicates), checked against integer semantics on every input at
//! small widths.
//!
//! Each property is checked twice. [`eval_bv`] evaluates the term directly,
//! and the SAT encoding must agree: the expected value is satisfiable and a
//! different value is not. Overflow predicates are checked with both operands
//! pinned to constants.

use tpt_solver_core::bv::{
    eval_bv, solve_bv, solve_bv_formulas, BvAssertion, BvFormula, BvOutcome, BvTerm,
};
use tpt_solver_core::bv_ops::{
    rotate_left, rotate_right, sadd_overflows, sign_extend, smul_overflows, ssub_overflows,
    uadd_overflows, umul_overflows, usub_overflows, zero_extend,
};

const FUEL: u64 = 50_000_000;

fn konst(width: u8, value: u128) -> BvTerm {
    BvTerm::constant(width, value).expect("width in range")
}

fn mask(width: u8) -> u128 {
    (1u128 << width) - 1
}

/// The `width`-bit two's-complement value of `raw`.
fn signed(raw: u128, width: u8) -> i128 {
    let w = u32::from(width);
    if (raw >> (w - 1)) & 1 == 0 {
        raw as i128
    } else {
        raw as i128 - (1i128 << w)
    }
}

/// Whether `value` fits in `width` bits as a two's-complement number.
fn fits_signed(value: i128, width: u8) -> bool {
    let half = 1i128 << (width - 1);
    (-half..half).contains(&value)
}

fn sat_term(term: BvTerm, value: u128, width: u8) -> bool {
    let assertion = BvAssertion::eq(term, konst(width, value)).expect("same width");
    match solve_bv(0, &[assertion], FUEL) {
        Some(BvOutcome::Sat(_)) => true,
        Some(BvOutcome::Unsat(_)) => false,
        None => panic!("the solver rejected a well-formed problem"),
    }
}

/// Checks a term of `width` bits against `expected` for constant operands,
/// both by evaluation and by the SAT encoding.
fn check_term(build: impl Fn() -> BvTerm, expected: u128, width: u8, what: &str) {
    assert_eq!(
        eval_bv(&build(), &[]),
        Some(expected),
        "{what}: evaluation gave the wrong value"
    );
    assert!(
        sat_term(build(), expected, width),
        "{what}: expected value is unsat"
    );
    assert!(
        !sat_term(build(), expected ^ 1, width),
        "{what}: a wrong value is sat"
    );
}

/// The operands as a pinned problem: `x` and `y` are variables 0 and 1, fixed
/// to the given values, and `predicate` must hold.
fn overflow_sat(
    width: u8,
    a: u128,
    b: u128,
    predicate: fn(BvTerm, BvTerm) -> Option<BvFormula>,
) -> bool {
    let x = BvTerm::var(0, width).expect("width");
    let y = BvTerm::var(1, width).expect("width");
    let formula = predicate(x.clone(), y.clone()).expect("widths agree");
    let pin = |v: BvTerm, value: u128| {
        BvFormula::Atom(BvAssertion::eq(v, konst(width, value)).expect("width"))
    };
    let formulas = [pin(x, a), pin(y, b), formula];
    match solve_bv_formulas(2, &formulas, FUEL) {
        Some(BvOutcome::Sat(_)) => true,
        Some(BvOutcome::Unsat(_)) => false,
        None => panic!("the solver rejected a well-formed problem"),
    }
}

#[test]
fn variable_shifts_agree_with_smt_lib_on_every_amount() {
    // Widths 3 and 5 are not powers of two, which is where the in-range test matters.
    for width in 1..=5u8 {
        for a in 0..=mask(width) {
            for amount in 0..=mask(width) {
                let left = if amount >= u128::from(width) {
                    0
                } else {
                    (a << amount) & mask(width)
                };
                let right = if amount >= u128::from(width) {
                    0
                } else {
                    a >> amount
                };
                let shl = || BvTerm::shl_by(konst(width, a), konst(width, amount)).expect("w");
                let lshr = || BvTerm::lshr_by(konst(width, a), konst(width, amount)).expect("w");
                check_term(shl, left, width, &format!("bvshl {a} {amount} w{width}"));
                check_term(lshr, right, width, &format!("bvlshr {a} {amount} w{width}"));
            }
        }
    }
}

#[test]
fn variable_shift_with_a_variable_amount_finds_the_amount() {
    // At width 8, 1 << s == 32 forces s == 5.
    let s = BvTerm::var(0, 8).expect("width");
    let shifted = BvTerm::shl_by(konst(8, 1), s).expect("width");
    let outcome = solve_bv(
        1,
        &[BvAssertion::eq(shifted, konst(8, 32)).expect("w")],
        FUEL,
    );
    match outcome {
        Some(BvOutcome::Sat(model)) => assert_eq!(model.values[0], 5),
        other => panic!("expected a model, got {other:?}"),
    }
}

#[test]
fn rotates_agree_with_bit_rotation() {
    for width in 1..=5u8 {
        for a in 0..=mask(width) {
            for k in 0..(2 * width) {
                let r = u32::from(k % width);
                let w = u32::from(width);
                let rotl = if r == 0 {
                    a
                } else {
                    ((a << r) | (a >> (w - r))) & mask(width)
                };
                let rotr = if r == 0 {
                    a
                } else {
                    ((a >> r) | (a << (w - r))) & mask(width)
                };
                check_term(
                    || rotate_left(konst(width, a), k).expect("w"),
                    rotl,
                    width,
                    &format!("rotl {a} {k} w{width}"),
                );
                check_term(
                    || rotate_right(konst(width, a), k).expect("w"),
                    rotr,
                    width,
                    &format!("rotr {a} {k} w{width}"),
                );
            }
        }
    }
}

#[test]
fn extensions_agree_with_integer_extension() {
    for width in 1..=4u8 {
        for extra in 1..=4u8 {
            let out = width + extra;
            for a in 0..=mask(width) {
                check_term(
                    || zero_extend(konst(width, a), extra).expect("w"),
                    a,
                    out,
                    &format!("zext {a} w{width}+{extra}"),
                );
                let sext = (signed(a, width) as u128) & mask(out);
                check_term(
                    || sign_extend(konst(width, a), extra).expect("w"),
                    sext,
                    out,
                    &format!("sext {a} w{width}+{extra}"),
                );
            }
        }
    }
}

type Predicate = fn(BvTerm, BvTerm) -> Option<BvFormula>;

fn check_overflow(name: &str, predicate: Predicate, expected: impl Fn(u128, u128, u8) -> bool) {
    for width in 1..=4u8 {
        for a in 0..=mask(width) {
            for b in 0..=mask(width) {
                let want = expected(a, b, width);
                assert_eq!(
                    overflow_sat(width, a, b, predicate),
                    want,
                    "{name} {a} {b} at width {width}"
                );
            }
        }
    }
}

#[test]
fn unsigned_overflow_predicates_match_integer_arithmetic() {
    check_overflow("uadd", uadd_overflows, |a, b, w| a + b > mask(w));
    check_overflow("usub", usub_overflows, |a, b, _| a < b);
    check_overflow("umul", umul_overflows, |a, b, w| a * b > mask(w));
}

#[test]
fn signed_overflow_predicates_match_integer_arithmetic() {
    check_overflow("sadd", sadd_overflows, |a, b, w| {
        !fits_signed(signed(a, w) + signed(b, w), w)
    });
    check_overflow("ssub", ssub_overflows, |a, b, w| {
        !fits_signed(signed(a, w) - signed(b, w), w)
    });
    check_overflow("smul", smul_overflows, |a, b, w| {
        !fits_signed(signed(a, w) * signed(b, w), w)
    });
}

#[test]
fn multiplication_overflow_is_rejected_above_64_bits() {
    let x = BvTerm::var(0, 65).expect("width");
    let y = BvTerm::var(1, 65).expect("width");
    assert!(umul_overflows(x.clone(), y.clone()).is_none());
    assert!(smul_overflows(x, y).is_none());
}

#[test]
fn bitwise_not_agrees_with_integer_complement() {
    for width in 1..=5u8 {
        for a in 0..=mask(width) {
            check_term(
                || BvTerm::not(konst(width, a)).expect("width"),
                !a & mask(width),
                width,
                &format!("bvnot {a} w{width}"),
            );
        }
    }
}
