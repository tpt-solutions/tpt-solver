//! The theory interface of the lazy DPLL(T) loop, and the linear-arithmetic theory
//! that implements it for QF_LRA and QF_LIA.
//!
//! The SAT engine decides the Boolean structure. For each complete propositional
//! assignment the loop asserts the literals of the theory atoms with
//! [`Theory::assert_lit`] and runs [`Theory::check`]. On a conflict the theory returns
//! the literals that caused it together with a Farkas certificate, and the loop sends
//! back the blocking clause "not all of these literals".
//!
//! This is the *lazy* scheme: the theory is consulted only on complete assignments,
//! so [`Theory::propagate`] reports nothing by default. Theory propagation would prune
//! earlier, but it is not needed for soundness.
//!
//! ## Integer mode
//!
//! In integer mode every variable is an integer and every atom has integer
//! coefficients and right-hand side. A literal's constraint is then tightened before
//! the rational engine sees it: a strict `L < r` becomes `L <= r - 1`, and the result
//! is divided by the gcd of its coefficients with the right-hand side rounded down
//! (the GCD test). A negated literal `not (L <= r)` becomes `-L <= -r - 1`. Each step
//! is valid over the integers, so a rational refutation of the tightened constraints
//! also refutes the integer problem.
//!
//! ## Integer mode: the non-negative domain
//!
//! In integer mode the theory's domain is the integer points with every coordinate
//! non-negative. The DPLL layer writes each free integer `x` as `x⁺ − x⁻` over two
//! non-negative coordinates, so nothing is lost: every integer has such a split. The
//! domain is what makes Gomory cuts valid. Feasibility is decided by
//! [`nonneg_vertex`], so the model it returns is a vertex of the non-negative region.
//!
//! ## Gomory cuts
//!
//! When the vertex has a fractional coordinate, [`LinearTheory::gomory_cut`] derives a
//! Chvátal–Gomory cut from the tableau row of that coordinate. The cut is described by
//! the multipliers `mu` over the trail's constraints, and [`gomory_constraint`] turns
//! them into a constraint. The derivation is in its doc comment, and the kernel
//! re-derives it from the same multipliers.

use crate::lra::{
    fourier_motzkin_with_fuel, lra_model, nonneg_vertex, FarkasCertificate, FmResult, LinConstraint,
};
use crate::rational::Rational;
use alloc::vec::Vec;
use core::cmp::Ordering;

/// The interface between the SAT engine and a theory.
///
/// Atoms are numbered by the theory. A literal is an atom index and a polarity:
/// `(atom, true)` asserts the atom, `(atom, false)` asserts its negation.
pub trait Theory {
    /// Pushes the literal onto the trail.
    fn assert_lit(&mut self, atom: usize, positive: bool);

    /// Literals the theory implies from the current trail. The lazy loop does not use
    /// theory propagation, so the default returns none.
    fn propagate(&mut self) -> Vec<(usize, bool)> {
        Vec::new()
    }

    /// Checks the trail for consistency within `fuel` steps.
    fn check(&mut self, fuel: u64) -> TheoryCheck;

    /// The current trail length, for use with [`Theory::backtrack`].
    fn trail_len(&self) -> usize;

    /// Pops the trail back to `len` literals.
    fn backtrack(&mut self, len: usize);
}

/// The verdict of [`Theory::check`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TheoryCheck {
    /// The trail is consistent. `values` gives one value per theory variable.
    Consistent(Vec<Rational>),
    /// The literals `lits` are jointly infeasible. `cert.multipliers[i]` is the Farkas
    /// multiplier of `lits[i]`, so `cert` is aligned with `lits`, not with the trail.
    Conflict {
        /// The conflicting literals, in trail order. All have a nonzero multiplier.
        lits: Vec<(usize, bool)>,
        /// The Farkas certificate over the constraints of `lits`.
        cert: FarkasCertificate,
    },
    /// The theory could not decide within its budget.
    Unknown,
}

/// The constraint that a literal asserts, in the form the rational engine checks.
///
/// `None` if integer tightening is requested for a constraint that is not integral.
pub fn literal_constraint(
    atom: &LinConstraint,
    positive: bool,
    int_mode: bool,
) -> Option<LinConstraint> {
    let base = if positive {
        atom.clone()
    } else {
        negate_real(atom)
    };
    if int_mode {
        tighten(&base)
    } else {
        Some(base)
    }
}

/// The exact real negation: `not (c <= r)` is `-c < -r`, and `not (c < r)` is
/// `-c <= -r`.
pub fn negate_real(c: &LinConstraint) -> LinConstraint {
    LinConstraint {
        coeffs: c.coeffs.iter().map(|x| x.neg()).collect(),
        rhs: c.rhs.neg(),
        strict: !c.strict,
    }
}

/// Integer tightening of a constraint whose coefficients and right-hand side are
/// integers. The result is non-strict. Returns `None` for a non-integral constraint
/// or on overflow.
pub fn tighten(c: &LinConstraint) -> Option<LinConstraint> {
    if !c.rhs.is_integer() || !c.coeffs.iter().all(|x| x.is_integer()) {
        return None;
    }
    let mut rhs = c.rhs.num()?;
    if c.strict {
        rhs = rhs.checked_sub(1)?;
    }
    let mut coeffs: Vec<i128> = c.coeffs.iter().map(|x| x.num()).collect::<Option<_>>()?;
    let g = coeffs.iter().fold(0i128, |acc, &x| gcd(acc, x));
    if g > 1 {
        for x in coeffs.iter_mut() {
            *x /= g;
        }
        rhs = rhs.div_euclid(g);
    }
    let coeffs = coeffs
        .into_iter()
        .map(|x| Rational::new(x, 1))
        .collect::<Option<Vec<_>>>()?;
    Some(LinConstraint {
        coeffs,
        rhs: Rational::new(rhs, 1)?,
        strict: false,
    })
}

/// Greatest common divisor of the absolute values (`gcd(0, x) = |x|`).
fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.wrapping_abs(), b.wrapping_abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// The linear-arithmetic theory: a conjunction of linear constraints over `n_vars`
/// variables, decided by the Simplex engine and explained by Fourier–Motzkin.
#[derive(Clone, Debug)]
pub struct LinearTheory {
    atoms: Vec<LinConstraint>,
    n_vars: usize,
    int_mode: bool,
    trail: Vec<(usize, bool)>,
}

impl LinearTheory {
    /// An empty theory over `n_vars` variables. In `int_mode` every variable is an
    /// integer.
    pub fn new(n_vars: usize, int_mode: bool) -> Self {
        Self {
            atoms: Vec::new(),
            n_vars,
            int_mode,
            trail: Vec::new(),
        }
    }

    /// Registers an atom and returns its index. The coefficients are padded to the
    /// theory's variable count.
    pub fn add_atom(&mut self, mut c: LinConstraint) -> usize {
        c.coeffs.resize(self.n_vars, Rational::zero());
        self.atoms.push(c);
        self.atoms.len() - 1
    }

    /// The atom's constraint, for the positive literal.
    pub fn atom(&self, index: usize) -> Option<&LinConstraint> {
        self.atoms.get(index)
    }
}

impl Theory for LinearTheory {
    fn assert_lit(&mut self, atom: usize, positive: bool) {
        self.trail.push((atom, positive));
    }

    fn check(&mut self, fuel: u64) -> TheoryCheck {
        let mut cons = Vec::with_capacity(self.trail.len());
        for &(atom, positive) in &self.trail {
            let Some(atom_c) = self.atoms.get(atom) else {
                return TheoryCheck::Unknown;
            };
            match literal_constraint(atom_c, positive, self.int_mode) {
                Some(c) => cons.push(c),
                None => return TheoryCheck::Unknown,
            }
        }
        if let Some(Some(mut values)) = feasibility(&cons, self.n_vars, self.int_mode) {
            values.resize(self.n_vars, Rational::zero());
            return TheoryCheck::Consistent(values);
        }
        // Infeasible, or undecided by Simplex. Simplex cannot decide every strict
        // system (`lra_model` returns `None` for some infeasible ones), so the conflict
        // is found by deletion: drop each constraint whose removal keeps the system
        // infeasible. The result is a small infeasible subset, which Fourier–Motzkin
        // can certify without blowing up. Fourier–Motzkin then decides the subset
        // exactly, and the certificate it returns is what the kernel re-checks.
        let core = minimal_infeasible(&cons);
        let sub: Vec<LinConstraint> = core.iter().map(|&k| cons[k].clone()).collect();
        match fourier_motzkin_with_fuel(&sub, fuel) {
            Some(FmResult::Unsat(cert)) => {
                let mut lits = Vec::new();
                let mut multipliers = Vec::new();
                for (j, m) in cert.multipliers.iter().enumerate() {
                    if !m.is_zero() {
                        if let Some(&lit) = core.get(j).and_then(|&k| self.trail.get(k)) {
                            lits.push(lit);
                            multipliers.push(*m);
                        }
                    }
                }
                if lits.is_empty() {
                    // A certificate with no nonzero multiplier cannot justify a
                    // conflict, so refuse to learn from it.
                    return TheoryCheck::Unknown;
                }
                TheoryCheck::Conflict {
                    lits,
                    cert: FarkasCertificate { multipliers },
                }
            }
            _ => TheoryCheck::Unknown,
        }
    }

    fn trail_len(&self) -> usize {
        self.trail.len()
    }

    fn backtrack(&mut self, len: usize) {
        self.trail.truncate(len);
    }
}

/// Feasibility of `cons` over `n_vars` variables. In integer mode the domain is the
/// non-negative points, so the nonnegative Simplex decides it. Otherwise the free
/// variables are handled by the split Simplex. Same answers as [`lra_model`]:
/// `Some(Some)` feasible, `Some(None)` infeasible, `None` undecided.
fn feasibility(
    cons: &[LinConstraint],
    n_vars: usize,
    int_mode: bool,
) -> Option<Option<Vec<Rational>>> {
    if int_mode {
        nonneg_vertex(cons, n_vars).map(|vertex| vertex.map(|v| v.values))
    } else {
        lra_model(cons)
    }
}

/// A Gomory cut derived from one fractional coordinate of the current vertex.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GomoryCut {
    /// Every trail literal, in trail order, with its multiplier. The multiplier of a
    /// literal is the coefficient of its constraint in the derivation of the cut. A
    /// literal with a non-integral multiplier must be in the lemma's clause.
    pub entries: Vec<((usize, bool), Rational)>,
    /// The cut, `Σ c_k·w_k <= d`, over the theory's variables. Integral.
    pub constraint: LinConstraint,
}

/// The Chvátal–Gomory cut for the multipliers `mu` over `premises`, all integral and
/// non-strict. Writing `A_i`, `b_i` for the premises and `f_i = ⌊mu_i⌋`:
///
/// * `c_k = ⌊Σ_i mu_i·A_ik⌋ − Σ_i f_i·A_ik`
/// * `d   = ⌊Σ_i mu_i·b_i⌋  − Σ_i f_i·b_i`
///
/// The cut `c·w <= d` holds at every integer point `w >= 0` that satisfies the
/// premises whose multiplier is not an integer. Proof: with `s_i = b_i − A_i·w`, the
/// identity `Σ_k a_k w_k + Σ_i mu_i s_i = Σ_i mu_i b_i` holds for every `w`, where
/// `a = Σ_i mu_i A_i`. Each term `⌊t⌋·y` with `y` a non-negative integer is at most
/// `t·y`, and `y` is integral. So `Σ_k ⌊a_k⌋ w_k + Σ_i f_i s_i <= Σ_i mu_i b_i`, the
/// left side is an integer, and rounding the right side down gives the claim. A
/// premise with an integral multiplier needs no assumption, since `f_i·s_i` is exact.
///
/// `None` when the lengths differ or on overflow.
pub fn gomory_constraint(premises: &[LinConstraint], mu: &[Rational]) -> Option<LinConstraint> {
    if premises.is_empty() || premises.len() != mu.len() {
        return None;
    }
    let n = premises[0].coeffs.len();
    if premises.iter().any(|p| p.coeffs.len() != n) {
        return None;
    }
    let floors: Vec<Rational> = mu.iter().map(|m| m.floor()).collect::<Option<_>>()?;
    let mut coeffs = Vec::with_capacity(n);
    for k in 0..n {
        let mut a = Rational::zero();
        let mut sub = Rational::zero();
        for ((p, m), f) in premises.iter().zip(mu).zip(&floors) {
            a = a.add(m.mul(p.coeffs[k])?)?;
            sub = sub.add(f.mul(p.coeffs[k])?)?;
        }
        coeffs.push(a.floor()?.add(sub.neg())?);
    }
    let mut beta = Rational::zero();
    let mut sub = Rational::zero();
    for ((p, m), f) in premises.iter().zip(mu).zip(&floors) {
        beta = beta.add(m.mul(p.rhs)?)?;
        sub = sub.add(f.mul(p.rhs)?)?;
    }
    let rhs = beta.floor()?.add(sub.neg())?;
    Some(LinConstraint::le(coeffs, rhs))
}

/// Whether `c` is violated at `values`: `c·values > rhs`. `None` on overflow.
fn violated(c: &LinConstraint, values: &[Rational]) -> Option<bool> {
    let mut lhs = Rational::zero();
    for (a, v) in c.coeffs.iter().zip(values) {
        lhs = lhs.add(a.mul(*v)?)?;
    }
    Some(lhs.cmp(c.rhs) == Ordering::Greater)
}

impl LinearTheory {
    /// The trail: the asserted atoms, in assertion order.
    pub fn trail(&self) -> &[(usize, bool)] {
        &self.trail
    }

    /// A Gomory cut that cuts off the current vertex, when there is one.
    ///
    /// Only in integer mode. The vertex is recomputed from the trail, so it is the one
    /// [`Theory::check`] returned. The cut comes from the tableau row of a fractional
    /// coordinate, and the cut is kept only if it is violated at that vertex. `None`
    /// when no coordinate is fractional or the derivation fails, and the caller then
    /// branches instead.
    pub fn gomory_cut(&self) -> Option<GomoryCut> {
        if !self.int_mode {
            return None;
        }
        let mut cons = Vec::with_capacity(self.trail.len());
        for &(atom, positive) in &self.trail {
            let atom_c = self.atoms.get(atom)?;
            cons.push(literal_constraint(atom_c, positive, true)?);
        }
        let vertex = nonneg_vertex(&cons, self.n_vars)??;
        let mu = vertex.gomory?;
        let constraint = gomory_constraint(&cons, &mu)?;
        if !violated(&constraint, &vertex.values)? {
            return None;
        }
        let entries = self.trail.iter().copied().zip(mu).collect();
        Some(GomoryCut {
            entries,
            constraint,
        })
    }
}

/// Indices of a minimal infeasible subset of `cons`, by deletion. A constraint is
/// dropped when the rest stays infeasible over the free relaxation, as decided by
/// Simplex. Fourier–Motzkin certifies over that same relaxation, so the subset is one
/// it can refute. In integer mode the non-negativity constraints are atoms on the
/// trail, so they are part of `cons` and the relaxation is then exact. A constraint
/// Simplex cannot classify is kept.
fn minimal_infeasible(cons: &[LinConstraint]) -> Vec<usize> {
    let mut core: Vec<usize> = (0..cons.len()).collect();
    let mut i = 0;
    while i < core.len() {
        let candidate: Vec<LinConstraint> = core
            .iter()
            .enumerate()
            .filter(|(pos, _)| *pos != i)
            .map(|(_, &k)| cons[k].clone())
            .collect();
        if matches!(lra_model(&candidate), Some(None)) {
            core.remove(i);
        } else {
            i += 1;
        }
    }
    core
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic)]
mod tests {
    use super::*;

    fn r(n: i64) -> Rational {
        Rational::from_i64(n)
    }

    fn le(coeffs: &[i64], rhs: i64) -> LinConstraint {
        LinConstraint::le(coeffs.iter().map(|&c| r(c)).collect(), r(rhs))
    }

    fn lt(coeffs: &[i64], rhs: i64) -> LinConstraint {
        LinConstraint::lt(coeffs.iter().map(|&c| r(c)).collect(), r(rhs))
    }

    #[test]
    fn tighten_strict_and_gcd() {
        // 2x < 3  ==>  2x <= 2  ==>  x <= 1
        assert_eq!(tighten(&lt(&[2], 3)), Some(le(&[1], 1)));
        // 2x <= 3  ==>  x <= 1
        assert_eq!(tighten(&le(&[2], 3)), Some(le(&[1], 1)));
        // -2x <= 3  ==>  -x <= 1  (x >= -1)
        assert_eq!(tighten(&le(&[-2], 3)), Some(le(&[-1], 1)));
        // -2x <= -3  ==>  -x <= -2  (x >= 2)
        assert_eq!(tighten(&le(&[-2], -3)), Some(le(&[-1], -2)));
    }

    #[test]
    fn negation_over_integers_is_the_next_integer() {
        // not (x <= 4) over the integers is x >= 5, i.e. -x <= -5.
        assert_eq!(
            literal_constraint(&le(&[1], 4), false, true),
            Some(le(&[-1], -5))
        );
        // not (x < 4) is x >= 4, i.e. -x <= -4.
        assert_eq!(
            literal_constraint(&lt(&[1], 4), false, true),
            Some(le(&[-1], -4))
        );
    }

    #[test]
    fn real_negation_keeps_strictness() {
        let n = literal_constraint(&le(&[1], 4), false, false);
        assert_eq!(n, Some(lt(&[-1], -4)));
    }

    #[test]
    fn integer_gap_is_refuted_by_tightening() {
        // 0 < x < 1 over the integers: x >= 1 and x <= 0 after tightening.
        let lo = literal_constraint(&lt(&[-1], 0), true, true);
        let hi = literal_constraint(&lt(&[1], 1), true, true);
        assert_eq!(lo, Some(le(&[-1], -1)));
        assert_eq!(hi, Some(le(&[1], 0)));
    }

    #[test]
    fn linear_theory_reports_conflict_with_aligned_certificate() {
        let mut th = LinearTheory::new(1, false);
        let a = th.add_atom(le(&[1], 0)); // x <= 0
        let b = th.add_atom(le(&[-1], -1)); // x >= 1
        let c = th.add_atom(le(&[1], 10)); // x <= 10, irrelevant
        th.assert_lit(a, true);
        th.assert_lit(b, true);
        th.assert_lit(c, true);
        match th.check(1_000_000) {
            TheoryCheck::Conflict { lits, cert } => {
                assert_eq!(lits.len(), cert.multipliers.len());
                assert!(lits.iter().all(|&(atom, _)| atom != c));
            }
            other => panic!("expected a conflict, got {other:?}"),
        }
    }

    #[test]
    fn linear_theory_consistent_point() {
        let mut th = LinearTheory::new(2, false);
        let a = th.add_atom(le(&[1, 1], 5));
        th.assert_lit(a, true);
        match th.check(1_000_000) {
            TheoryCheck::Consistent(values) => assert_eq!(values.len(), 2),
            other => panic!("expected a point, got {other:?}"),
        }
    }

    #[test]
    fn backtrack_restores_the_trail() {
        let mut th = LinearTheory::new(1, false);
        let a = th.add_atom(le(&[1], 0));
        th.assert_lit(a, true);
        let mark = th.trail_len();
        th.assert_lit(a, false);
        th.backtrack(mark);
        assert_eq!(th.trail_len(), mark);
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic)]
mod gomory_tests {
    use super::*;
    use alloc::vec;

    fn r(n: i64) -> Rational {
        Rational::from_i64(n)
    }

    fn lcg(seed: &mut u64) -> u64 {
        *seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        *seed >> 33
    }

    fn pick(seed: &mut u64, lo: i64, hi: i64) -> i64 {
        lo + (lcg(seed) % u64::try_from(hi - lo + 1).unwrap()) as i64
    }

    /// Whether the integer constraint `c` holds at the integer `point`.
    fn holds(c: &LinConstraint, point: &[i128]) -> bool {
        let lhs: i128 = c
            .coeffs
            .iter()
            .zip(point)
            .map(|(a, &p)| a.num().unwrap_or_default() * p)
            .sum();
        lhs <= c.rhs.num().unwrap_or_default()
    }

    /// Whether the rational constraint `c` holds at `values`, exactly.
    fn holds_rational(c: &LinConstraint, values: &[Rational]) -> bool {
        let mut lhs = Rational::zero();
        for (a, v) in c.coeffs.iter().zip(values) {
            lhs = lhs.add(a.mul(*v).unwrap()).unwrap();
        }
        lhs.cmp(c.rhs) != Ordering::Greater
    }

    /// Every point of `{0..=bound}^n`.
    fn box_points(n: usize, bound: i128) -> Vec<Vec<i128>> {
        let mut out = vec![Vec::new()];
        for _ in 0..n {
            out = out
                .into_iter()
                .flat_map(|p| {
                    (0..=bound).map(move |v| {
                        let mut q = p.clone();
                        q.push(v);
                        q
                    })
                })
                .collect();
        }
        out
    }

    #[test]
    fn gomory_constraint_keeps_every_integer_point_of_its_premises() {
        // Arbitrary integer premises and arbitrary rational multipliers, of either sign.
        // The cut must hold at every nonnegative integer point that satisfies all the
        // premises. This tests the derivation itself, independently of the tableau.
        let mut seed = 42_u64;
        let mut cuts = 0_usize;
        for _ in 0..400 {
            let n = pick(&mut seed, 1, 3) as usize;
            let m = pick(&mut seed, 1, 4) as usize;
            let mut premises = Vec::new();
            let mut mu = Vec::new();
            for _ in 0..m {
                let mut coeffs = Vec::new();
                for _ in 0..n {
                    coeffs.push(r(pick(&mut seed, -3, 3)));
                }
                premises.push(LinConstraint::le(coeffs, r(pick(&mut seed, -4, 6))));
                let num = pick(&mut seed, -6, 6) as i128;
                let den = pick(&mut seed, 1, 3) as i128;
                mu.push(Rational::new(num, den).unwrap());
            }
            let Some(cut) = gomory_constraint(&premises, &mu) else {
                continue;
            };
            cuts += 1;
            assert!(cut.coeffs.iter().all(|c| c.is_integer()) && cut.rhs.is_integer());
            for point in box_points(n, 6) {
                let satisfies = premises.iter().all(|p| holds(p, &point));
                if satisfies {
                    assert!(
                        holds(&cut, &point),
                        "cut {cut:?} excludes {point:?} from premises {premises:?} with {mu:?}"
                    );
                }
            }
        }
        assert!(cuts > 300);
    }

    #[test]
    fn linear_theory_is_sound_and_its_cuts_are_valid_over_nonnegative_integers() {
        let mut seed = 7_u64;
        let mut cuts = 0_usize;
        for _ in 0..400 {
            let n = pick(&mut seed, 1, 3) as usize;
            let m = pick(&mut seed, 1, 5) as usize;
            let mut theory = LinearTheory::new(n, true);
            let mut constraints = Vec::new();
            for _ in 0..m {
                let mut coeffs = Vec::new();
                for _ in 0..n {
                    coeffs.push(r(pick(&mut seed, -3, 3)));
                }
                let c = LinConstraint::le(coeffs, r(pick(&mut seed, -4, 6)));
                theory.add_atom(c.clone());
                constraints.push(c);
            }
            for atom in 0..m {
                theory.assert_lit(atom, true);
            }
            let points = box_points(n, 6);
            match theory.check(1_000_000) {
                TheoryCheck::Consistent(values) => {
                    assert!(values.iter().all(|v| !v.is_negative()));
                    assert!(constraints.iter().all(|c| holds_rational(c, &values)));
                }
                TheoryCheck::Conflict { .. } => {
                    // A conflict is a refutation over the reals, so no integer point works.
                    for point in &points {
                        assert!(!constraints.iter().all(|c| holds(c, point)));
                    }
                }
                TheoryCheck::Unknown => {}
            }
            if let Some(cut) = theory.gomory_cut() {
                cuts += 1;
                assert_eq!(cut.entries.len(), m);
                for point in &points {
                    if constraints.iter().all(|c| holds(c, point)) {
                        assert!(holds(&cut.constraint, point));
                    }
                }
            }
        }
        assert!(cuts > 0, "no Gomory cut was ever derived");
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic)]
mod nonneg_atom_tests {
    use super::*;

    fn c(coeffs: &[i64], rhs: i64) -> LinConstraint {
        LinConstraint::le(
            coeffs.iter().map(|&x| Rational::from_i64(x)).collect(),
            Rational::from_i64(rhs),
        )
    }

    #[test]
    fn a_non_negativity_conflict_is_explained_by_the_bound_atoms() {
        // w1 + w2 <= -1 is feasible over the reals, but not over the non-negative
        // reals. The bound atoms -w1 <= 0 and -w2 <= 0 make the refutation a Farkas
        // certificate over atoms, which the kernel can check.
        let mut theory = LinearTheory::new(2, true);
        theory.add_atom(c(&[1, 1], -1));
        theory.add_atom(c(&[-1, 0], 0));
        theory.add_atom(c(&[0, -1], 0));
        for atom in 0..3 {
            theory.assert_lit(atom, true);
        }
        match theory.check(1_000_000) {
            TheoryCheck::Conflict { lits, cert } => {
                assert_eq!(lits.len(), cert.multipliers.len());
                assert!(lits.iter().any(|&(atom, _)| atom == 0));
            }
            other => panic!("expected a conflict, got {other:?}"),
        }
    }

    #[test]
    fn without_the_bound_atoms_the_same_system_is_undecided() {
        // The same system without its bound atoms: the free relaxation is feasible, so
        // there is no certificate, and the theory must not invent one.
        let mut theory = LinearTheory::new(2, true);
        theory.add_atom(c(&[1, 1], -1));
        theory.assert_lit(0, true);
        assert!(matches!(
            theory.check(1_000_000),
            TheoryCheck::Unknown | TheoryCheck::Consistent(_)
        ));
    }
}
