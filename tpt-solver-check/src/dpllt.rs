//! Lazy DPLL(T) certificate checking: the kernel's half of the linear-arithmetic
//! theory.
//!
//! * **Lemma** ([`check_theory_lemma`]): a clause over atom variables, with a Farkas
//!   certificate aligned to it. The kernel rebuilds the constraints of the literals
//!   the clause negates, tightens them in integer mode, and re-checks the certificate.
//!   The tightening is written here, not borrowed from the engine.
//! * **SAT model** ([`check_dpllt_sat`]): every clause has a true literal; each atom's
//!   literal holds at the returned values under real semantics; in integer mode every
//!   value is integral. For integral values the real reading of a negated literal is
//!   the integer reading, so no tightening is needed here.
//!
//! The UNSAT answer as a whole is checked by the caller: it re-validates the clauses
//! together with the lemmas through the LRAT checker.

use crate::lra::{check_farkas, check_lra_model};
use crate::outcome::Outcome;
use alloc::vec::Vec;
use tpt_solver_core::dpllt::{GomoryCertificate, TheoryAtom};
use tpt_solver_core::lra::{FarkasCertificate, LinConstraint};
use tpt_solver_core::rational::Rational;

/// The constraint that a literal asserts, in the form the rational Farkas check uses.
/// `positive` is the atom's polarity in the model or clause. `None` when the integer
/// tightening does not apply.
fn literal_constraint(
    atom: &LinConstraint,
    positive: bool,
    int_mode: bool,
) -> Option<LinConstraint> {
    let mut c = if positive {
        atom.clone()
    } else {
        LinConstraint {
            coeffs: atom.coeffs.iter().map(|x| x.neg()).collect(),
            rhs: atom.rhs.neg(),
            strict: !atom.strict,
        }
    };
    if !int_mode {
        return Some(c);
    }
    if c.rhs.den() != 1 || c.coeffs.iter().any(|x| x.den() != 1) {
        return None;
    }
    let mut rhs = c.rhs.num();
    if c.strict {
        rhs = rhs.checked_sub(1)?;
    }
    let mut coeffs: Vec<i128> = c.coeffs.iter().map(|x| x.num()).collect();
    let g = coeffs.iter().fold(0i128, |acc, &x| gcd(acc, x));
    if g > 1 {
        for x in coeffs.iter_mut() {
            *x /= g;
        }
        rhs = rhs.div_euclid(g);
    }
    c.coeffs = coeffs
        .into_iter()
        .map(|x| Rational::new(x, 1))
        .collect::<Option<Vec<_>>>()?;
    c.rhs = Rational::new(rhs, 1)?;
    c.strict = false;
    Some(c)
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.wrapping_abs(), b.wrapping_abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Finds the atom for a SAT variable.
fn atom_of(atoms: &[TheoryAtom], var: i32) -> Option<&TheoryAtom> {
    atoms.iter().find(|a| a.var == var)
}

/// Checks one theory lemma. The clause must consist of atom variables only. Each
/// literal `l` in the clause negates the theory literal that asserts `-l`, so the
/// constraints are built from `-l`. The certificate must be aligned with the clause.
pub fn check_theory_lemma(
    atoms: &[TheoryAtom],
    int_mode: bool,
    clause: &[i32],
    cert: &FarkasCertificate,
) -> Outcome {
    if cert.multipliers.len() != clause.len() {
        return Outcome::Reject;
    }
    let mut constraints = Vec::with_capacity(clause.len());
    for &lit in clause {
        let var = lit.checked_abs();
        let Some(atom) = var.and_then(|v| atom_of(atoms, v)) else {
            return Outcome::Reject;
        };
        // The clause literal negates the asserted one, so an atom that appears as
        // a negative literal was asserted positively.
        let asserted_positive = lit < 0;
        match literal_constraint(&atom.constraint, asserted_positive, int_mode) {
            Some(c) => constraints.push(c),
            None => return Outcome::Inconclusive,
        }
    }
    check_farkas(&constraints, cert)
}

/// `⌊r⌋` for a canonical rational.
fn floor_of(r: Rational) -> Option<Rational> {
    Rational::new(r.num().div_euclid(r.den()), 1)
}

/// The Gomory cut for `premises` (integral, non-strict) and multipliers `mu`, written
/// here independently of the engine. With `f_i = ⌊mu_i⌋`:
/// `c_k = ⌊Σ_i mu_i·A_ik⌋ − Σ_i f_i·A_ik` and `d = ⌊Σ_i mu_i·b_i⌋ − Σ_i f_i·b_i`.
fn gomory_formula(premises: &[LinConstraint], mu: &[Rational]) -> Option<LinConstraint> {
    if premises.is_empty() || premises.len() != mu.len() {
        return None;
    }
    let n = premises[0].coeffs.len();
    if premises.iter().any(|p| p.coeffs.len() != n) {
        return None;
    }
    let floors: Vec<Rational> = mu.iter().map(|&m| floor_of(m)).collect::<Option<_>>()?;
    let mut coeffs = Vec::with_capacity(n);
    for k in 0..n {
        let mut a = Rational::zero();
        let mut sub = Rational::zero();
        for ((p, &m), &f) in premises.iter().zip(mu).zip(&floors) {
            a = a.add(m.mul(p.coeffs[k])?)?;
            sub = sub.add(f.mul(p.coeffs[k])?)?;
        }
        coeffs.push(floor_of(a)?.add(sub.neg())?);
    }
    let mut beta = Rational::zero();
    let mut sub = Rational::zero();
    for ((p, &m), &f) in premises.iter().zip(mu).zip(&floors) {
        beta = beta.add(m.mul(p.rhs)?)?;
        sub = sub.add(f.mul(p.rhs)?)?;
    }
    let rhs = floor_of(beta)?.add(sub.neg())?;
    Some(LinConstraint::le(coeffs, rhs))
}

/// Checks one Gomory cut lemma. The cut atom must appear positively in the clause.
/// Every asserted premise with a non-integral multiplier must be negated in the clause.
/// The kernel rebuilds the premises' tightened constraints and the cut from the
/// multipliers, and compares it with the cut atom's tightened constraint.
pub fn check_gomory_lemma(
    atoms: &[TheoryAtom],
    int_mode: bool,
    clause: &[i32],
    cert: &GomoryCertificate,
) -> Outcome {
    if !int_mode || !clause.contains(&cert.cut) {
        return Outcome::Reject;
    }
    let mut premises = Vec::with_capacity(cert.premises.len());
    let mut mus = Vec::with_capacity(cert.premises.len());
    for &(lit, mu) in &cert.premises {
        let Some(atom) = lit.checked_abs().and_then(|v| atom_of(atoms, v)) else {
            return Outcome::Reject;
        };
        if mu.den() != 1 && !clause.contains(&-lit) {
            return Outcome::Reject;
        }
        match literal_constraint(&atom.constraint, lit > 0, true) {
            Some(c) => premises.push(c),
            None => return Outcome::Inconclusive,
        }
        mus.push(mu);
    }
    let Some(cut_atom) = atom_of(atoms, cert.cut) else {
        return Outcome::Reject;
    };
    let (Some(expected), Some(actual)) = (
        gomory_formula(&premises, &mus),
        literal_constraint(&cut_atom.constraint, true, true),
    ) else {
        return Outcome::Inconclusive;
    };
    match literal_constraint(&expected, true, true) {
        Some(expected) if expected == actual => Outcome::Accept,
        Some(_) => Outcome::Reject,
        None => Outcome::Inconclusive,
    }
}

/// Checks a SAT model of the lazy problem. `bools[v - 1]` is the value of variable
/// `v`, and `values` gives one value per theory variable. In integer mode the values are
/// the non-negative split coordinates, so a negative one is rejected.
pub fn check_dpllt_sat(
    atoms: &[TheoryAtom],
    int_mode: bool,
    clauses: &[Vec<i32>],
    bools: &[bool],
    values: &[Rational],
) -> Outcome {
    let truth = |lit: i32| -> Option<bool> {
        let v = usize::try_from(lit.checked_abs()?.checked_sub(1)?).ok()?;
        let value = *bools.get(v)?;
        Some(if lit > 0 { value } else { !value })
    };

    for clause in clauses {
        let mut satisfied = false;
        for &lit in clause {
            match truth(lit) {
                Some(true) => {
                    satisfied = true;
                    break;
                }
                Some(false) => {}
                None => return Outcome::Inconclusive,
            }
        }
        if !satisfied {
            return Outcome::Reject;
        }
    }

    if int_mode && values.iter().any(|v| v.den() != 1 || v.is_negative()) {
        return Outcome::Reject;
    }

    let mut constraints = Vec::with_capacity(atoms.len());
    for atom in atoms {
        let Some(value) = truth(atom.var) else {
            return Outcome::Inconclusive;
        };
        // Real reading of the literal. Integral values make it the integer reading.
        match literal_constraint(&atom.constraint, value, false) {
            Some(c) => constraints.push(c),
            None => return Outcome::Inconclusive,
        }
    }
    check_lra_model(&constraints, values)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    fn r(n: i64) -> Rational {
        Rational::from_i64(n)
    }

    fn le(coeffs: &[i64], rhs: i64) -> LinConstraint {
        LinConstraint::le(coeffs.iter().map(|&c| r(c)).collect(), r(rhs))
    }

    fn lt(coeffs: &[i64], rhs: i64) -> LinConstraint {
        LinConstraint::lt(coeffs.iter().map(|&c| r(c)).collect(), r(rhs))
    }

    fn atoms() -> Vec<TheoryAtom> {
        vec![
            TheoryAtom {
                var: 1,
                constraint: lt(&[1], 1),
            },
            TheoryAtom {
                var: 2,
                constraint: lt(&[-1], 0),
            },
        ]
    }

    #[test]
    fn accepts_the_integer_gap_lemma() {
        // x < 1 and -x < 0 is refuted over the integers: x <= 0 and x >= 1.
        // Clause (-1 or -2) negates both asserted literals.
        let cert = FarkasCertificate {
            multipliers: vec![r(1), r(1)],
        };
        assert_eq!(
            check_theory_lemma(&atoms(), true, &[-1, -2], &cert),
            Outcome::Accept
        );
    }

    #[test]
    fn rejects_the_same_lemma_over_the_reals() {
        // Over the reals 0 < x < 1 is satisfiable, so the certificate is bogus.
        let cert = FarkasCertificate {
            multipliers: vec![r(1), r(1)],
        };
        assert_eq!(
            check_theory_lemma(&atoms(), false, &[-1, -2], &cert),
            Outcome::Reject
        );
    }

    #[test]
    fn rejects_a_lemma_with_an_unknown_atom_or_bad_alignment() {
        let cert = FarkasCertificate {
            multipliers: vec![r(1)],
        };
        assert_eq!(
            check_theory_lemma(&atoms(), true, &[-1, -2], &cert),
            Outcome::Reject
        );
        let cert2 = FarkasCertificate {
            multipliers: vec![r(1), r(1)],
        };
        assert_eq!(
            check_theory_lemma(&atoms(), true, &[-9, -2], &cert2),
            Outcome::Reject
        );
    }

    #[test]
    fn sat_model_must_be_integral_in_integer_mode() {
        let clauses = vec![vec![1]];
        let a = vec![TheoryAtom {
            var: 1,
            constraint: le(&[2], 1),
        }];
        // x = 1/2 satisfies 2x <= 1 over the reals but is not an integer model.
        let half = Rational::new(1, 2).unwrap_or_else(|| r(0));
        assert_eq!(
            check_dpllt_sat(&a, true, &clauses, &[true], &[half]),
            Outcome::Reject
        );
        assert_eq!(
            check_dpllt_sat(&a, false, &clauses, &[true], &[half]),
            Outcome::Accept
        );
    }

    #[test]
    fn sat_model_must_satisfy_clauses() {
        let a = vec![TheoryAtom {
            var: 1,
            constraint: le(&[1], 0),
        }];
        assert_eq!(
            check_dpllt_sat(&a, true, &[vec![-1]], &[true], &[r(0)]),
            Outcome::Reject
        );
    }
}
