//! Derived bit-vector operations: rotates, extensions and overflow predicates.
//!
//! Each one is built from the primitive [`BvTerm`] and [`BvFormula`] forms, so
//! the bit-blaster needs no extra cases. Every builder returns `None` on a
//! width error, as the `BvTerm` constructors do.

use alloc::boxed::Box;
use alloc::vec;

use crate::bv::{BvAssertion, BvFormula, BvTerm};

/// The most significant bit of `t`, as a one-bit term.
fn sign_bit(t: &BvTerm) -> Option<BvTerm> {
    let top = t.width().checked_sub(1)?;
    BvTerm::extract(t.clone(), top, top)
}

/// `lhs == rhs` as a formula; `None` on a width mismatch.
fn equal(lhs: BvTerm, rhs: BvTerm) -> Option<BvFormula> {
    BvAssertion::eq(lhs, rhs).map(BvFormula::Atom)
}

/// Rotate `arg` left by `k` bits. `k` is taken modulo the width.
pub fn rotate_left(arg: BvTerm, k: u8) -> Option<BvTerm> {
    let w = arg.width();
    let k = k % w;
    if k == 0 {
        return Some(arg);
    }
    // The low `w - k` bits move up by `k`, and the top `k` bits wrap to the bottom.
    let moved_up = BvTerm::extract(arg.clone(), w - 1 - k, 0)?;
    let wrapped = BvTerm::extract(arg, w - 1, w - k)?;
    BvTerm::concat(moved_up, wrapped)
}

/// Rotate `arg` right by `k` bits. `k` is taken modulo the width.
pub fn rotate_right(arg: BvTerm, k: u8) -> Option<BvTerm> {
    let w = arg.width();
    rotate_left(arg, (w - k % w) % w)
}

/// Zero-extend `arg` by `by` bits.
pub fn zero_extend(arg: BvTerm, by: u8) -> Option<BvTerm> {
    if by == 0 {
        return Some(arg);
    }
    BvTerm::concat(BvTerm::constant(by, 0)?, arg)
}

/// Sign-extend `arg` by `by` bits, copying its most significant bit.
pub fn sign_extend(arg: BvTerm, by: u8) -> Option<BvTerm> {
    if by == 0 {
        return Some(arg);
    }
    let sign = sign_bit(&arg)?;
    let mut high = sign.clone();
    for _ in 1..by {
        high = BvTerm::concat(sign.clone(), high)?;
    }
    BvTerm::concat(high, arg)
}

/// Unsigned addition overflows: the wrapped sum is below an operand.
pub fn uadd_overflows(x: BvTerm, y: BvTerm) -> Option<BvFormula> {
    let sum = BvTerm::add(x.clone(), y)?;
    BvAssertion::ult(sum, x).map(BvFormula::Atom)
}

/// Unsigned subtraction overflows (borrows): `x < y`.
pub fn usub_overflows(x: BvTerm, y: BvTerm) -> Option<BvFormula> {
    BvAssertion::ult(x, y).map(BvFormula::Atom)
}

/// Unsigned multiplication overflows: the full product has a nonzero high
/// half. Needs the double-width product to fit in 128 bits, so the width is
/// at most 64.
pub fn umul_overflows(x: BvTerm, y: BvTerm) -> Option<BvFormula> {
    let w = x.width();
    if y.width() != w || w > 64 {
        return None;
    }
    let product = BvTerm::mul(zero_extend(x, w)?, zero_extend(y, w)?)?;
    let high = BvTerm::extract(product, 2 * w - 1, w)?;
    Some(BvFormula::Not(Box::new(equal(
        high,
        BvTerm::constant(w, 0)?,
    )?)))
}

/// Signed addition overflows: both operands have the same sign and the sum
/// has the other one.
pub fn sadd_overflows(x: BvTerm, y: BvTerm) -> Option<BvFormula> {
    let sum = BvTerm::add(x.clone(), y.clone())?;
    let (sx, sy, ss) = (sign_bit(&x)?, sign_bit(&y)?, sign_bit(&sum)?);
    Some(BvFormula::And(vec![
        equal(sx.clone(), sy)?,
        BvFormula::Not(Box::new(equal(ss, sx)?)),
    ]))
}

/// Signed subtraction overflows: the operands differ in sign and the
/// difference has the sign of `y`.
pub fn ssub_overflows(x: BvTerm, y: BvTerm) -> Option<BvFormula> {
    let diff = BvTerm::sub(x.clone(), y.clone())?;
    let (sx, sy, sd) = (sign_bit(&x)?, sign_bit(&y)?, sign_bit(&diff)?);
    Some(BvFormula::And(vec![
        BvFormula::Not(Box::new(equal(sx.clone(), sy)?)),
        BvFormula::Not(Box::new(equal(sd, sx)?)),
    ]))
}

/// Signed multiplication overflows: the exact double-width product is not the
/// sign-extension of its low half. Needs the width to be at most 64.
pub fn smul_overflows(x: BvTerm, y: BvTerm) -> Option<BvFormula> {
    let w = x.width();
    if y.width() != w || w > 64 {
        return None;
    }
    let product = BvTerm::mul(sign_extend(x, w)?, sign_extend(y, w)?)?;
    let low = BvTerm::extract(product.clone(), w - 1, 0)?;
    let back = sign_extend(low, w)?;
    Some(BvFormula::Not(Box::new(equal(back, product)?)))
}

/// `x` negated when `flag` (a one-bit term) is set, and `x` otherwise. Uses
/// `(x xor m) - m` with `m` all ones when `flag` is set and zero otherwise.
fn cond_negate(x: BvTerm, flag: BvTerm) -> Option<BvTerm> {
    let w = x.width();
    let mask = if w == 1 {
        flag
    } else {
        sign_extend(flag, w - 1)?
    };
    BvTerm::sub(BvTerm::xor(x, mask.clone())?, mask)
}

/// The absolute value of `x` in two's complement, wrapping at `MIN`.
fn abs_value(x: BvTerm) -> Option<BvTerm> {
    let flag = sign_bit(&x)?;
    cond_negate(x, flag)
}

/// Signed division, rounding toward zero (SMT-LIB `bvsdiv`). Built from the
/// unsigned quotient of the absolute values, so a zero divisor gives the
/// SMT-LIB result: `1` for a negative dividend and all ones otherwise.
pub fn sdiv(lhs: BvTerm, rhs: BvTerm) -> Option<BvTerm> {
    if lhs.width() != rhs.width() {
        return None;
    }
    let negative = BvTerm::xor(sign_bit(&lhs)?, sign_bit(&rhs)?)?;
    let quotient = BvTerm::udiv(abs_value(lhs)?, abs_value(rhs)?)?;
    cond_negate(quotient, negative)
}

/// Signed remainder, with the sign of the dividend (SMT-LIB `bvsrem`).
pub fn srem(lhs: BvTerm, rhs: BvTerm) -> Option<BvTerm> {
    if lhs.width() != rhs.width() {
        return None;
    }
    let negative = sign_bit(&lhs)?;
    let remainder = BvTerm::urem(abs_value(lhs)?, abs_value(rhs)?)?;
    cond_negate(remainder, negative)
}

/// Signed modulus, with the sign of the divisor (SMT-LIB `bvsmod`).
///
/// Let `u = |lhs| urem |rhs|`. The result is `u` with the sign of `lhs`
/// applied, then `rhs` added when the two operands have different signs,
/// unless `u` is zero (which gives zero).
pub fn smod(lhs: BvTerm, rhs: BvTerm) -> Option<BvTerm> {
    let w = lhs.width();
    if rhs.width() != w {
        return None;
    }
    let (sign_s, sign_t) = (sign_bit(&lhs)?, sign_bit(&rhs)?);
    let u = BvTerm::urem(abs_value(lhs)?, abs_value(rhs.clone())?)?;
    let base = cond_negate(u.clone(), sign_s.clone())?;
    // `u | -u` has its top bit set exactly when `u` is nonzero.
    let nonzero = sign_bit(&BvTerm::or(u.clone(), BvTerm::neg(u)?)?)?;
    let differ = BvTerm::xor(sign_s, sign_t)?;
    let gate = BvTerm::and(differ, nonzero)?;
    let gate_mask = if w == 1 {
        gate
    } else {
        sign_extend(gate, w - 1)?
    };
    BvTerm::add(base, BvTerm::and(rhs, gate_mask)?)
}
