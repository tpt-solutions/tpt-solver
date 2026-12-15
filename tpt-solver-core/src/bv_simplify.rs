//! Rewriting of bit-vector terms before bit-blasting, to shrink the circuits.
//!
//! The pass does two things, bottom-up:
//!
//! * **Constant folding.** A term whose operands are all constants is replaced by
//!   its value, computed by [`eval_bv`], the same evaluator the kernel's model check
//!   uses in spirit.
//! * **Identities.** Each rule holds for every value of its variables, for example
//!   `x & 0 = 0`, `x ^ x = 0`, `x + 0 = x`, `not not x = x`, and a shift by at least
//!   the width gives zero. Rules that would need a width or a value the term does not
//!   have are not applied.
//!
//! Variables are never removed, so the variable numbering and the model shape do not
//! change. A simplified term has the same width as the original. Every rewrite is
//! tested against the evaluator on every input at small widths.

use crate::bv::{eval_bv, BvAssertion, BvBinOp, BvFormula, BvTerm};
use alloc::boxed::Box;

/// Mask for a width in `1..=128`.
fn mask(width: u8) -> u128 {
    if width >= 128 {
        u128::MAX
    } else {
        (1u128 << width) - 1
    }
}

/// The constant value of a term, if it is one.
fn as_const(t: &BvTerm) -> Option<u128> {
    match t {
        BvTerm::Const { value, .. } => Some(*value),
        _ => None,
    }
}

/// Replaces `t` by its value when it has no variables, and returns it otherwise.
fn fold(t: BvTerm) -> BvTerm {
    let no_vars = !has_var(&t);
    if no_vars {
        let width = t.width();
        if let Some(value) = eval_bv(&t, &[]) {
            return BvTerm::Const {
                width,
                value: value & mask(width),
            };
        }
    }
    t
}

/// Whether a term contains a variable.
fn has_var(t: &BvTerm) -> bool {
    match t {
        BvTerm::Var { .. } => true,
        BvTerm::Const { .. } => false,
        BvTerm::Not { arg } | BvTerm::Neg { arg } => has_var(arg),
        BvTerm::BinOp { lhs, rhs, .. } | BvTerm::Concat { hi: lhs, lo: rhs } => {
            has_var(lhs) || has_var(rhs)
        }
        BvTerm::Shift { arg, .. } | BvTerm::Extract { arg, .. } => has_var(arg),
    }
}

/// The value zero of a width, as a term.
fn zero(width: u8) -> BvTerm {
    BvTerm::Const { width, value: 0 }
}

/// The all-ones value of a width, as a term.
fn ones(width: u8) -> BvTerm {
    BvTerm::Const {
        width,
        value: mask(width),
    }
}

/// Simplifies a term. The result has the same width and the same value on every
/// input.
#[must_use]
pub fn simplify_term(term: &BvTerm) -> BvTerm {
    match term {
        BvTerm::Var { .. } | BvTerm::Const { .. } => term.clone(),
        BvTerm::Not { arg } => {
            let a = simplify_term(arg);
            match a {
                BvTerm::Not { arg: inner } => *inner,
                other => fold(BvTerm::Not {
                    arg: Box::new(other),
                }),
            }
        }
        BvTerm::Neg { arg } => {
            let a = simplify_term(arg);
            match a {
                BvTerm::Neg { arg: inner } => *inner,
                other => fold(BvTerm::Neg {
                    arg: Box::new(other),
                }),
            }
        }
        BvTerm::BinOp { op, lhs, rhs } => {
            let l = simplify_term(lhs);
            let r = simplify_term(rhs);
            simplify_binop(*op, l, r)
        }
        BvTerm::Shift { left, arg, amount } => {
            let a = simplify_term(arg);
            let width = a.width();
            if *amount == 0 {
                a
            } else if *amount >= width {
                zero(width)
            } else {
                fold(BvTerm::Shift {
                    left: *left,
                    arg: Box::new(a),
                    amount: *amount,
                })
            }
        }
        BvTerm::Concat { hi, lo } => fold(BvTerm::Concat {
            hi: Box::new(simplify_term(hi)),
            lo: Box::new(simplify_term(lo)),
        }),
        BvTerm::Extract { arg, hi, lo } => {
            let a = simplify_term(arg);
            // A full-width extract is the identity.
            if *lo == 0 && a.width() == hi.wrapping_add(1) {
                a
            } else {
                fold(BvTerm::Extract {
                    arg: Box::new(a),
                    hi: *hi,
                    lo: *lo,
                })
            }
        }
    }
}

fn simplify_binop(op: BvBinOp, l: BvTerm, r: BvTerm) -> BvTerm {
    let width = l.width();
    let (lc, rc) = (as_const(&l), as_const(&r));
    let rebuild = |l: BvTerm, r: BvTerm| BvTerm::BinOp {
        op,
        lhs: Box::new(l),
        rhs: Box::new(r),
    };
    // Identities that need a constant on one side. `other` is the non-constant side.
    match op {
        BvBinOp::And => {
            if lc == Some(0) || rc == Some(0) {
                return zero(width);
            }
            if lc == Some(mask(width)) {
                return r;
            }
            if rc == Some(mask(width)) {
                return l;
            }
            if l == r {
                return l;
            }
        }
        BvBinOp::Or => {
            if lc == Some(mask(width)) || rc == Some(mask(width)) {
                return ones(width);
            }
            if lc == Some(0) {
                return r;
            }
            if rc == Some(0) {
                return l;
            }
            if l == r {
                return l;
            }
        }
        BvBinOp::Xor => {
            if lc == Some(0) {
                return r;
            }
            if rc == Some(0) {
                return l;
            }
            if l == r {
                return zero(width);
            }
        }
        BvBinOp::Add => {
            if lc == Some(0) {
                return r;
            }
            if rc == Some(0) {
                return l;
            }
        }
        BvBinOp::Sub => {
            if rc == Some(0) {
                return l;
            }
            if l == r {
                return zero(width);
            }
        }
        BvBinOp::Mul => {
            if lc == Some(0) || rc == Some(0) {
                return zero(width);
            }
            if lc == Some(1) {
                return r;
            }
            if rc == Some(1) {
                return l;
            }
        }
        BvBinOp::Udiv => {
            if rc == Some(1) {
                return l;
            }
        }
        BvBinOp::Urem => {
            if rc == Some(1) {
                return zero(width);
            }
        }
        BvBinOp::Shl | BvBinOp::Lshr => {
            // A zero shift amount leaves the value unchanged, and a zero value stays
            // zero under any shift.
            if rc == Some(0) {
                return l;
            }
            if lc == Some(0) {
                return zero(width);
            }
        }
    }
    fold(rebuild(l, r))
}

/// Simplifies both sides of an assertion.
#[must_use]
pub fn simplify_assertion(a: &BvAssertion) -> BvAssertion {
    match a {
        BvAssertion::Eq(l, r) => BvAssertion::Eq(simplify_term(l), simplify_term(r)),
        BvAssertion::Ult(l, r) => BvAssertion::Ult(simplify_term(l), simplify_term(r)),
        BvAssertion::Slt(l, r) => BvAssertion::Slt(simplify_term(l), simplify_term(r)),
        BvAssertion::Ule(l, r) => BvAssertion::Ule(simplify_term(l), simplify_term(r)),
        BvAssertion::Sle(l, r) => BvAssertion::Sle(simplify_term(l), simplify_term(r)),
    }
}

/// Simplifies the atoms of a formula, and folds constants through the Boolean
/// connectives.
#[must_use]
pub fn simplify_formula(f: &BvFormula) -> BvFormula {
    match f {
        BvFormula::Const(b) => BvFormula::Const(*b),
        BvFormula::Atom(a) => BvFormula::Atom(simplify_assertion(a)),
        BvFormula::Not(inner) => match simplify_formula(inner) {
            BvFormula::Const(b) => BvFormula::Const(!b),
            BvFormula::Not(x) => *x,
            other => BvFormula::Not(Box::new(other)),
        },
        BvFormula::And(parts) => {
            let mut kept = alloc::vec::Vec::new();
            for p in parts {
                match simplify_formula(p) {
                    BvFormula::Const(true) => {}
                    BvFormula::Const(false) => return BvFormula::Const(false),
                    other => kept.push(other),
                }
            }
            match kept.len() {
                0 => BvFormula::Const(true),
                1 => kept.remove(0),
                _ => BvFormula::And(kept),
            }
        }
        BvFormula::Or(parts) => {
            let mut kept = alloc::vec::Vec::new();
            for p in parts {
                match simplify_formula(p) {
                    BvFormula::Const(false) => {}
                    BvFormula::Const(true) => return BvFormula::Const(true),
                    other => kept.push(other),
                }
            }
            match kept.len() {
                0 => BvFormula::Const(false),
                1 => kept.remove(0),
                _ => BvFormula::Or(kept),
            }
        }
    }
}

/// Whether every variable id in the assertions is below `var_count`, and every
/// occurrence of an id has the same width.
///
/// The blaster rejects such input with `None`. Simplification can remove an
/// occurrence (`x & 0` drops `x`), so the check runs before it, and the rejection
/// does not depend on which occurrences survive.
#[must_use]
pub fn vars_consistent(assertions: &[BvAssertion], var_count: u32) -> bool {
    fn walk(t: &BvTerm, var_count: u32, widths: &mut alloc::vec::Vec<Option<u8>>) -> bool {
        match t {
            BvTerm::Var { id, width } => {
                if *id >= var_count {
                    return false;
                }
                let slot = &mut widths[*id as usize];
                match slot {
                    Some(w) => *w == *width,
                    None => {
                        *slot = Some(*width);
                        true
                    }
                }
            }
            BvTerm::Const { .. } => true,
            BvTerm::Not { arg } | BvTerm::Neg { arg } => walk(arg, var_count, widths),
            BvTerm::BinOp { lhs, rhs, .. } | BvTerm::Concat { hi: lhs, lo: rhs } => {
                walk(lhs, var_count, widths) && walk(rhs, var_count, widths)
            }
            BvTerm::Shift { arg, .. } | BvTerm::Extract { arg, .. } => walk(arg, var_count, widths),
        }
    }
    let mut widths: alloc::vec::Vec<Option<u8>> = alloc::vec![None; var_count as usize];
    assertions.iter().all(|a| match a {
        BvAssertion::Eq(l, r)
        | BvAssertion::Ult(l, r)
        | BvAssertion::Slt(l, r)
        | BvAssertion::Ule(l, r)
        | BvAssertion::Sle(l, r) => {
            walk(l, var_count, &mut widths) && walk(r, var_count, &mut widths)
        }
    })
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::bv::BvAssertion;

    fn v(id: u32, width: u8) -> BvTerm {
        BvTerm::var(id, width).unwrap()
    }

    fn k(width: u8, value: u128) -> BvTerm {
        BvTerm::constant(width, value).unwrap()
    }

    /// Every input of `vars` variables at `width` bits.
    fn all_envs(vars: u32, width: u8) -> Vec<Vec<u128>> {
        let n = 1u128 << (width as u32 * vars);
        (0..n)
            .map(|code| {
                (0..vars)
                    .map(|i| (code >> (width as u32 * i)) & mask(width))
                    .collect()
            })
            .collect()
    }

    /// Builds random terms of width `w` over `vars` variables, from every operation,
    /// with constants 0, 1 and all-ones so the identity rules fire.
    fn lcg(seed: &mut u64) -> u64 {
        *seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        *seed >> 33
    }

    fn gen(seed: &mut u64, vars: u32, w: u8, depth: u32) -> BvTerm {
        if depth == 0 || lcg(seed) % 4 == 0 {
            return match lcg(seed) % 4 {
                0 => k(w, 0),
                1 => k(w, 1),
                2 => k(w, mask(w)),
                _ => v((lcg(seed) % vars as u64) as u32, w),
            };
        }
        let a = gen(seed, vars, w, depth - 1);
        match lcg(seed) % 11 {
            0 => BvTerm::not(a).unwrap(),
            1 => BvTerm::neg(a).unwrap(),
            2 => BvTerm::and(a, gen(seed, vars, w, depth - 1)).unwrap(),
            3 => BvTerm::or(a, gen(seed, vars, w, depth - 1)).unwrap(),
            4 => BvTerm::xor(a, gen(seed, vars, w, depth - 1)).unwrap(),
            5 => BvTerm::add(a, gen(seed, vars, w, depth - 1)).unwrap(),
            6 => BvTerm::sub(a, gen(seed, vars, w, depth - 1)).unwrap(),
            7 => BvTerm::mul(a, gen(seed, vars, w, depth - 1)).unwrap(),
            8 => BvTerm::udiv(a, gen(seed, vars, w, depth - 1)).unwrap(),
            9 => BvTerm::urem(a, gen(seed, vars, w, depth - 1)).unwrap(),
            _ => BvTerm::shl(a, (lcg(seed) % (w as u64 + 1)) as u8).unwrap(),
        }
    }

    #[test]
    fn rewrites_preserve_value_on_every_input() {
        let mut seed = 0x0bad_c0de_0000_0001u64;
        for width in 1..=3u8 {
            for _case in 0..300 {
                let t = gen(&mut seed, 2, width, 4);
                let s = simplify_term(&t);
                assert_eq!(s.width(), t.width(), "width changed by {t:?}");
                for env in all_envs(2, width) {
                    assert_eq!(
                        eval_bv(&s, &env),
                        eval_bv(&t, &env),
                        "value changed: {t:?} -> {s:?} at {env:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn identities_fire_on_the_obvious_cases() {
        let x = v(0, 8);
        assert_eq!(
            simplify_term(&BvTerm::and(x.clone(), k(8, 0)).unwrap()),
            k(8, 0)
        );
        assert_eq!(
            simplify_term(&BvTerm::and(x.clone(), k(8, 0xff)).unwrap()),
            x
        );
        assert_eq!(
            simplify_term(&BvTerm::xor(x.clone(), x.clone()).unwrap()),
            k(8, 0)
        );
        assert_eq!(
            simplify_term(&BvTerm::sub(x.clone(), x.clone()).unwrap()),
            k(8, 0)
        );
        assert_eq!(simplify_term(&BvTerm::add(x.clone(), k(8, 0)).unwrap()), x);
        assert_eq!(
            simplify_term(&BvTerm::not(BvTerm::not(x.clone()).unwrap()).unwrap()),
            x
        );
        assert_eq!(
            simplify_term(&BvTerm::neg(BvTerm::neg(x.clone()).unwrap()).unwrap()),
            x
        );
        assert_eq!(simplify_term(&BvTerm::shl(x.clone(), 8).unwrap()), k(8, 0));
        assert_eq!(simplify_term(&BvTerm::shl(x.clone(), 0).unwrap()), x);
        assert_eq!(
            simplify_term(&BvTerm::mul(x.clone(), k(8, 0)).unwrap()),
            k(8, 0)
        );
        assert_eq!(
            simplify_term(&BvTerm::urem(x.clone(), k(8, 1)).unwrap()),
            k(8, 0)
        );
    }

    #[test]
    fn constants_fold_to_their_value() {
        let t = BvTerm::add(k(8, 200), k(8, 100)).unwrap();
        assert_eq!(simplify_term(&t), k(8, 44));
    }

    #[test]
    fn simplification_shrinks_the_blasted_circuit() {
        use crate::bv::{blast_bv, blast_bv_unsimplified};
        // (x & 0) + y == 5 is just y == 5 after simplification.
        let x = v(0, 8);
        let y = v(1, 8);
        let lhs = BvTerm::add(BvTerm::and(x, k(8, 0)).unwrap(), y).unwrap();
        let a = vec![BvAssertion::eq(lhs, k(8, 5)).unwrap()];
        let raw = blast_bv_unsimplified(2, &a).unwrap();
        let opt = blast_bv(2, &a).unwrap();
        assert!(
            opt.clauses.len() < raw.clauses.len(),
            "simplified {} clauses, raw {}",
            opt.clauses.len(),
            raw.clauses.len()
        );
    }
}
