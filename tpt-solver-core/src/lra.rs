//! QF_LRA linear constraints and a Fourier–Motzkin UNSAT prover.
//!
//! The prover eliminates variables one at a time; every derived constraint is a
//! *nonnegative* combination of the originals, so when elimination reaches a
//! contradiction (`0 <= negative`) the accumulated multiplier vector is a valid
//! **Farkas certificate** — exactly what `tpt_solver_check::lra::check_farkas`
//! re-validates. This is the LRA counterpart of the SAT RUP proof: the kernel never
//! trusts the engine, it re-derives.

use crate::rational::Rational;
use alloc::vec::Vec;

/// A linear constraint in canonical form: `Σ coeffs[i]·x_i <= rhs`, or
/// `Σ coeffs[i]·x_i < rhs` when [`strict`](Self::strict) is set.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinConstraint {
    /// Coefficient of each variable, in a fixed variable order shared by every
    /// constraint in the system.
    pub coeffs: Vec<Rational>,
    /// The right-hand side of the bound.
    pub rhs: Rational,
    /// `true` for a strict inequality (`<`), `false` for `<=`.
    pub strict: bool,
}

impl LinConstraint {
    /// A non-strict constraint `coeffs·x <= rhs`.
    pub fn le(coeffs: Vec<Rational>, rhs: Rational) -> Self {
        Self {
            coeffs,
            rhs,
            strict: false,
        }
    }

    /// A strict constraint `coeffs·x < rhs`.
    pub fn lt(coeffs: Vec<Rational>, rhs: Rational) -> Self {
        Self {
            coeffs,
            rhs,
            strict: true,
        }
    }
}

/// A Farkas certificate: nonnegative multipliers, one per original constraint, whose
/// weighted sum of the constraints yields a direct contradiction (`0 <= negative`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FarkasCertificate {
    /// One nonnegative multiplier per original constraint, in input order.
    pub multipliers: Vec<Rational>,
}

/// Result of the UNSAT search.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FmResult {
    /// The system is feasible (no contradiction found).
    Sat,
    /// The system is infeasible; the certificate proves it.
    Unsat(FarkasCertificate),
}

#[derive(Clone, Debug)]
struct Internal {
    coeffs: Vec<Rational>,
    rhs: Rational,
    /// `true` if the derived constraint is strict. A nonnegative combination is
    /// strict as soon as one strict constraint with a positive multiplier takes part.
    strict: bool,
    /// Accreted multipliers over the *original* constraints.
    mult: Vec<Rational>,
}

/// Run Fourier–Motzkin elimination with no budget.
///
/// Elimination can grow the constraint set doubly exponentially, so untrusted input
/// should go through [`fourier_motzkin_with_fuel`] instead.
pub fn fourier_motzkin(input: &[LinConstraint]) -> Option<FmResult> {
    fourier_motzkin_with_fuel(input, u64::MAX)
}

/// The largest bit length among the rationals of two rows.
fn row_bits(a: &Internal, b: &Internal) -> u32 {
    let rows = [a, b];
    rows.iter()
        .flat_map(|r| {
            r.coeffs
                .iter()
                .chain(r.mult.iter())
                .chain(core::iter::once(&r.rhs))
        })
        .map(|x| x.bit_len())
        .max()
        .unwrap_or(0)
}

/// Run Fourier–Motzkin elimination, spending one unit of `fuel` per derived
/// constraint.
///
/// Returns [`FmResult::Unsat`] with a Farkas certificate when a contradiction is
/// found, otherwise [`FmResult::Sat`]. Returns `None` if exact arithmetic overflows
/// or `fuel` is exhausted (caller should treat as "could not decide", never as a
/// sound answer).
#[allow(clippy::needless_range_loop)]
pub fn fourier_motzkin_with_fuel(input: &[LinConstraint], fuel: u64) -> Option<FmResult> {
    let mut fuel = fuel;
    if input.is_empty() {
        return Some(FmResult::Sat);
    }
    let n = input[0].coeffs.len();
    let row_cost = (n + input.len()) as u64;
    let mut cons: Vec<Internal> = input
        .iter()
        .enumerate()
        .map(|(i, c)| {
            let mut mult = vec![Rational::zero(); input.len()];
            mult[i] = Rational::from_i64(1);
            Internal {
                coeffs: c.coeffs.clone(),
                rhs: c.rhs,
                strict: c.strict,
                mult,
            }
        })
        .collect();

    for k in 0..n {
        let mut next: Vec<Internal> = Vec::new();
        // Constraints not involving x_k are carried forward unchanged. Each copy
        // costs a full row, the same as a derived row, so a wide system with no
        // pairs to combine still spends fuel on its copies.
        for c in &cons {
            if c.coeffs[k].is_zero() {
                if fuel < row_cost {
                    return None;
                }
                fuel -= row_cost;
                next.push(c.clone());
            }
        }
        // Combine each upper bound (coeff > 0) with each lower bound (coeff < 0).
        for ui in &cons {
            if ui.coeffs[k].is_negative() {
                continue;
            }
            for lj in &cons {
                // Every pair examined costs one unit, including pairs whose signs do
                // not match. Without this, the quadratic scan over `cons` was not
                // charged, and a large system with few sign-matched pairs ran far past
                // its fuel budget.
                if fuel == 0 {
                    return None;
                }
                fuel -= 1;
                if !lj.coeffs[k].is_negative() {
                    continue;
                }
                // m1 = -coeff(lj) > 0, m2 = coeff(ui) > 0.
                // Each derived row costs one unit per coefficient and per multiplier,
                // so fuel bounds memory as well as time on wide systems.
                // Arithmetic on a row costs about the square of its limb count, so
                // a row of wide rationals is charged more than a narrow one. Rows of
                // at most 64 bits pay one unit, as before.
                let limbs = u64::from(row_bits(ui, lj).div_ceil(64).max(1));
                let cost = row_cost.saturating_mul(limbs * limbs);
                if fuel < cost {
                    return None;
                }
                fuel -= cost;
                let m1 = lj.coeffs[k].neg();
                let m2 = ui.coeffs[k];
                let mut nc = vec![Rational::zero(); n];
                let nrhs = ui.rhs.mul(m1)?.add(lj.rhs.mul(m2)?)?;
                let mut nmult = vec![Rational::zero(); input.len()];
                for j in 0..n {
                    if j == k {
                        continue;
                    }
                    nc[j] = ui.coeffs[j].mul(m1)?.add(lj.coeffs[j].mul(m2)?)?;
                }
                for j in 0..input.len() {
                    nmult[j] = ui.mult[j].mul(m1)?.add(lj.mult[j].mul(m2)?)?;
                }
                next.push(Internal {
                    coeffs: nc,
                    rhs: nrhs,
                    strict: ui.strict || lj.strict,
                    mult: nmult,
                });
            }
        }
        // Pruning compares every pair of derived rows, so charge the pairs.
        let pairs = (next.len() as u64).saturating_mul(next.len() as u64);
        if fuel < pairs {
            return None;
        }
        fuel -= pairs;
        prune_dominated(&mut next);
        cons = next;
    }

    for c in &cons {
        // With every variable eliminated the row reads `0 <= rhs` (or `0 < rhs` when
        // strict). It is a contradiction when that fails.
        let contradiction = if c.strict {
            !c.rhs.is_positive()
        } else {
            c.rhs.is_negative()
        };
        if c.coeffs.iter().all(|x| x.is_zero()) && contradiction {
            return Some(FmResult::Unsat(FarkasCertificate {
                multipliers: c.mult.clone(),
            }));
        }
    }
    Some(FmResult::Sat)
}

/// Drops every row that another row with the same coefficients dominates.
///
/// Among rows with equal coefficients, the one with the smaller right-hand side
/// is tighter, and a strict row is tighter than a non-strict one at the same bound.
/// A dropped row only loses its multiplier, which becomes zero, so any Farkas
/// certificate built from the kept rows is still valid. Without this step the rows
/// grow doubly exponentially with each eliminated variable, and the fuel runs out
/// on systems with a few variables.
fn prune_dominated(rows: &mut Vec<Internal>) {
    fn dominates(a: &Internal, b: &Internal) -> bool {
        match a.rhs.cmp(b.rhs) {
            core::cmp::Ordering::Less => true,
            core::cmp::Ordering::Equal => a.strict || !b.strict,
            core::cmp::Ordering::Greater => false,
        }
    }
    let n = rows.len();
    let mut keep = vec![true; n];
    for i in 0..n {
        for j in 0..n {
            if i == j || !keep[j] || rows[i].coeffs != rows[j].coeffs {
                continue;
            }
            // Drop i when j is at least as tight. For identical rows, drop the later one.
            if dominates(&rows[j], &rows[i]) && (!dominates(&rows[i], &rows[j]) || j < i) {
                keep[i] = false;
                break;
            }
        }
    }
    let mut idx = 0;
    rows.retain(|_| {
        let k = keep[idx];
        idx += 1;
        k
    });
}

/// A Simplex tableau for QF_LRA feasibility, with a two-phase start.
///
/// Two layouts share this code. In the *split* layout (used by [`lra_model`]) each
/// variable `x` becomes `x⁺ − x⁻` with both halves non-negative, so every variable is
/// free. In the *nonnegative* layout (used by [`nonneg_vertex`]) the columns are the
/// variables themselves, so the search is over non-negative points only.
///
/// The prover's job here is narrow: *given* that Fourier–Motzkin already decided the
/// system is feasible, find one concrete satisfying assignment. That assignment is
/// never trusted — `tpt_solver_check::lra::check_lra_model` re-substitutes it into the
/// original constraints and rejects any that don't actually hold. So an imperfect
/// Simplex only ever degrades a SAT answer to `Inconclusive`, never to a wrong
/// `Accept`.
struct Tableau {
    /// `rows[i][c]` is the coefficient of column `c`; `rows[i][ncols]` is the RHS.
    rows: Vec<Vec<Rational>>,
    /// `basis[i]` is the column index basic in row `i`.
    basis: Vec<usize>,
    /// `negated[i]` is true when row `i` was multiplied by −1 to make its RHS
    /// non-negative. Its artificial column is the one basic at the start.
    negated: Vec<bool>,
    /// Number of original variables.
    n_vars: usize,
    n_constraints: usize,
    /// Number of structural columns: `2 · n_vars` when split, `n_vars` otherwise.
    n_struct: usize,
    /// Whether the structural columns are the `x⁺`/`x⁻` halves.
    split: bool,
    art_start: usize,
    ncols: usize,
}

impl Tableau {
    /// The split layout over the variables of `constraints`.
    fn build(constraints: &[LinConstraint]) -> Option<Tableau> {
        let n = constraints.first()?.coeffs.len();
        Tableau::build_with(constraints, n, true)
    }

    /// The tableau for `constraints` over `n` variables, in the given layout.
    fn build_with(constraints: &[LinConstraint], n: usize, split: bool) -> Option<Tableau> {
        let m = constraints.len();
        let n_struct = if split { 2 * n } else { n };
        let art_start = n_struct + m;
        let ncols = n_struct + m + m; // structural, slack, artificial (per row)

        let mut rows: Vec<Vec<Rational>> = Vec::with_capacity(m);
        let mut basis: Vec<usize> = Vec::with_capacity(m);
        let mut negated: Vec<bool> = Vec::with_capacity(m);
        for (i, c) in constraints.iter().enumerate() {
            if c.coeffs.len() != n {
                return None;
            }
            let mut row = vec![Rational::zero(); ncols + 1];
            for (j, coeff) in c.coeffs.iter().enumerate() {
                row[j] = *coeff;
                if split {
                    row[n + j] = coeff.neg();
                }
            }
            row[n_struct + i] = Rational::from_i64(1);
            let mut rhs = c.rhs;
            if rhs.is_negative() {
                for cell in row[..ncols].iter_mut() {
                    *cell = cell.neg();
                }
                rhs = rhs.neg();
                row[art_start + i] = Rational::from_i64(1);
                basis.push(art_start + i);
                negated.push(true);
            } else {
                basis.push(n_struct + i);
                negated.push(false);
            }
            row[ncols] = rhs;
            rows.push(row);
        }

        Some(Tableau {
            rows,
            basis,
            negated,
            n_vars: n,
            n_constraints: m,
            n_struct,
            split,
            art_start,
            ncols,
        })
    }

    /// Phase-1 objective row: the sum of the artificial columns. Returned as a row in
    /// the same shape as `rows` (`len == ncols + 1`).
    #[allow(clippy::needless_range_loop)]
    fn phase1_objective(&self) -> Option<Vec<Rational>> {
        let mut obj = vec![Rational::zero(); self.ncols + 1];
        for (i, &b) in self.basis.iter().enumerate() {
            if b >= self.art_start {
                for c in 0..=self.ncols {
                    obj[c] = obj[c].add(self.rows[i][c])?;
                }
            }
        }
        Some(obj)
    }

    /// Phase 1: drives the sum of artificials to zero. `Some(true)` when feasible,
    /// `Some(false)` when infeasible, and `None` when undecided (exact-arithmetic
    /// overflow or the iteration budget ran out).
    #[allow(clippy::needless_range_loop)]
    fn phase1(&mut self, max_iter: u64) -> Option<bool> {
        let mut obj = self.phase1_objective()?;
        let mut iter = 0u64;
        loop {
            if iter >= max_iter {
                return None;
            }
            iter += 1;
            // Entering column: a nonbasic column whose reduced cost is negative (i.e.
            // `obj[c] > 0` in our `z = obj_rhs - Σ obj[c]·x_c` tableau), so increasing it
            // lowers the phase-1 objective (the sum of artificials). It must also have
            // a positive pivot to keep the basis feasible.
            //
            // Artificial columns are excluded here: `obj[c]` is only a valid reduced
            // cost for columns with true phase-1 cost 0 (`c_j - z_j = -z_j = obj[c]`).
            // Artificials have cost 1, so their real reduced cost is `1 - obj[c]`, not
            // `obj[c]` — treating them the same way would let a nonbasic artificial
            // with `0 < obj[c] <= 1` look "improving" and re-enter the basis, which
            // only reintroduces infeasibility it already left.
            let mut entering: Option<usize> = None;
            let mut best = Rational::zero();
            for c in 0..self.art_start {
                if self.basis.contains(&c) {
                    continue;
                }
                if !obj[c].is_positive() {
                    continue;
                }
                let has_positive_pivot =
                    (0..self.n_constraints).any(|p| self.rows[p][c].is_positive());
                if !has_positive_pivot {
                    continue;
                }
                if entering.is_none() || obj[c].cmp(best) == core::cmp::Ordering::Greater {
                    best = obj[c];
                    entering = Some(c);
                }
            }
            let q = match entering {
                Some(c) => c,
                None => {
                    // No pivotable improving column. If any improving column exists at
                    // all the objective is unbounded below => infeasible; otherwise we
                    // have reached optimality.
                    let unbounded = (0..self.art_start)
                        .any(|c| !self.basis.contains(&c) && obj[c].is_positive());
                    if unbounded {
                        return Some(false);
                    }
                    break;
                }
            };
            // Ratio test: minimize rhs[p] / rows[p][q] over rows with positive pivot.
            let mut leaving: Option<usize> = None;
            let mut best_ratio: Option<Rational> = None;
            for p in 0..self.n_constraints {
                let piv = self.rows[p][q];
                if piv.is_negative() || piv.is_zero() {
                    continue;
                }
                let ratio = self.rows[p][self.ncols].checked_div(piv)?;
                match best_ratio {
                    None => {
                        best_ratio = Some(ratio);
                        leaving = Some(p);
                    }
                    Some(br) => {
                        if ratio.cmp(br) == core::cmp::Ordering::Less {
                            best_ratio = Some(ratio);
                            leaving = Some(p);
                        }
                    }
                }
            }
            let p = match leaving {
                Some(p) => p,
                None => return Some(false), // unbounded below => infeasible
            };
            self.pivot(p, q, &mut obj)?;
        }

        // Feasibility: sum of artificials must be exactly zero.
        Some(obj[self.ncols].is_zero())
    }

    /// Two-phase Simplex. Returns `Some(Some(model))` on feasibility, `Some(None)` if
    /// infeasible, and `None` on exact-arithmetic overflow or resource exhaustion.
    fn solve(&mut self, max_iter: u64) -> Option<Option<Vec<Rational>>> {
        if !self.phase1(max_iter)? {
            return Some(None);
        }
        Some(Some(self.model()?))
    }

    /// The current basic solution: basic structural columns take their row RHS, the
    /// nonbasic ones are zero (their lower bound).
    fn point(&self) -> Vec<Rational> {
        let mut values = vec![Rational::zero(); self.n_struct];
        for (i, &b) in self.basis.iter().enumerate() {
            if b < self.n_struct {
                values[b] = self.rows[i][self.ncols];
            }
        }
        values
    }

    /// The original variables' values from the current basic solution.
    fn model(&self) -> Option<Vec<Rational>> {
        let values = self.point();
        if !self.split {
            return Some(values);
        }
        let mut model = Vec::with_capacity(self.n_vars);
        for j in 0..self.n_vars {
            model.push(values[j].add(values[self.n_vars + j].neg())?);
        }
        Some(model)
    }

    /// The Gomory multipliers of the first basic structural column whose value is
    /// fractional, or `None` when every such value is integral.
    ///
    /// The multipliers `mu` satisfy: over the original constraints, `Σ_i mu[i]·(row i)`
    /// has exactly the tableau row's coefficients on the structural and slack columns,
    /// and its right-hand side is the basic value. Row `i` was built as the constraint
    /// `A_i·x + s_i = b_i`, times `−1` when negated. The column that started as the
    /// identity in row `i` is the slack when not negated and the artificial when
    /// negated, so its entry in the final tableau is `B⁻¹e_i`, the `i`-th multiplier.
    /// Only meaningful for the nonnegative layout.
    fn gomory_row(&self) -> Option<Vec<Rational>> {
        let r = self
            .basis
            .iter()
            .enumerate()
            .find(|&(i, &b)| b < self.n_struct && !self.rows[i][self.ncols].is_integer())
            .map(|(i, _)| i)?;
        let mut mu = Vec::with_capacity(self.n_constraints);
        for i in 0..self.n_constraints {
            let col = if self.negated[i] {
                self.art_start + i
            } else {
                self.n_struct + i
            };
            let entry = self.rows[r][col];
            mu.push(if self.negated[i] { entry.neg() } else { entry });
        }
        Some(mu)
    }

    /// Pivot row `p` so that column `q` becomes basic, updating `obj` as a normal row.
    #[allow(clippy::needless_range_loop)]
    fn pivot(&mut self, p: usize, q: usize, obj: &mut [Rational]) -> Option<()> {
        let pivot_val = self.rows[p][q];
        if pivot_val.is_zero() {
            return None;
        }
        // Normalize the pivot row.
        for c in 0..=self.ncols {
            self.rows[p][c] = self.rows[p][c].checked_div(pivot_val)?;
        }
        let pivot_row = self.rows[p].clone();
        // Zero out column `q` in every other row (including the objective).
        for r in 0..self.n_constraints {
            if r == p {
                continue;
            }
            let factor = self.rows[r][q];
            if factor.is_zero() {
                continue;
            }
            for c in 0..=self.ncols {
                let term = pivot_row[c].mul(factor)?;
                self.rows[r][c] = self.rows[r][c].add(term.neg())?;
            }
        }
        let obj_factor = obj[q];
        if !obj_factor.is_zero() {
            for c in 0..=self.ncols {
                let term = pivot_row[c].mul(obj_factor)?;
                obj[c] = obj[c].add(term.neg())?;
            }
        }
        self.basis[p] = q;
        Some(())
    }
}

/// A vertex of the non-negative feasible region of a system, with the Gomory multipliers
/// of one fractional coordinate when there is one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vertex {
    /// The coordinates of the vertex, one per variable. All are non-negative.
    pub values: Vec<Rational>,
    /// `Some(mu)` when a coordinate is fractional: the Gomory multipliers, one per
    /// constraint, as described on `Tableau::gomory_row`.
    pub gomory: Option<Vec<Rational>>,
}

/// Finds a vertex of `{ x ∈ Q^n : x ≥ 0, constraints }` with the two-phase Simplex.
///
/// Returns `Some(Some(vertex))` if the region is non-empty, `Some(None)` if it is empty,
/// and `None` when undecided. Strict constraints are not supported and give `None`.
pub fn nonneg_vertex(constraints: &[LinConstraint], n: usize) -> Option<Option<Vertex>> {
    if constraints.iter().any(|c| c.strict) {
        return None;
    }
    if constraints.is_empty() {
        return Some(Some(Vertex {
            values: vec![Rational::zero(); n],
            gomory: None,
        }));
    }
    let mut tab = Tableau::build_with(constraints, n, false)?;
    // The same decision budget as `solve_nonstrict`.
    let max_iter = (tab.ncols as u64 + 1) * (tab.n_constraints as u64 + 1) * 100;
    if !tab.phase1(max_iter)? {
        return Some(None);
    }
    Some(Some(Vertex {
        values: tab.point(),
        gomory: tab.gomory_row(),
    }))
}

/// Find one satisfying assignment for a feasible QF_LRA system (given in `<=` form).
///
/// Returns:
/// * `Some(Some(model))` — a model (one value per original variable) that the caller
///   should revalidate with `tpt_solver_check::lra::check_lra_model`.
/// * `Some(None)` — the system is infeasible (no model exists).
/// * `None` — exact arithmetic overflowed or iteration budget was exhausted; treated
///   as "could not decide", never as a sound answer.
pub fn lra_model(constraints: &[LinConstraint]) -> Option<Option<Vec<Rational>>> {
    if constraints.is_empty() {
        // Vacuously feasible: the empty assignment satisfies the empty system.
        return Some(Some(Vec::new()));
    }
    if !constraints.iter().any(|c| c.strict) {
        return solve_nonstrict(constraints);
    }
    // Strict constraints `a·x < b` are not representable in the simplex, which only
    // handles `<=`. Any model of the system `a·x <= b - ε` (ε > 0) is a model of the
    // strict original, because `b - ε < b`. So search with a shrinking ε. A model
    // found this way is exact. An infeasible shifted system does not prove the
    // original infeasible, so that case stays undecided (`None`).
    for shift_bits in [8_u32, 16, 24, 32, 48, 64, 96] {
        let Some(eps) = Rational::new(1, 1_i128 << shift_bits) else {
            continue;
        };
        let shifted: Option<Vec<LinConstraint>> = constraints
            .iter()
            .map(|c| {
                let rhs = if c.strict {
                    c.rhs.add(eps.neg())?
                } else {
                    c.rhs
                };
                Some(LinConstraint::le(c.coeffs.clone(), rhs))
            })
            .collect();
        let Some(shifted) = shifted else {
            continue;
        };
        if let Some(Some(model)) = solve_nonstrict(&shifted) {
            return Some(Some(model));
        }
    }
    // Every shift is infeasible, which says nothing about the strict system by
    // itself. The non-strict relaxation contains every solution of the strict system,
    // so if the relaxation is infeasible, so is the original. That case is decided
    // here. A feasible relaxation with an empty interior for the strict constraints
    // stays undecided, as before.
    let relaxed: Vec<LinConstraint> = constraints
        .iter()
        .map(|c| LinConstraint::le(c.coeffs.clone(), c.rhs))
        .collect();
    if let Some(None) = solve_nonstrict(&relaxed) {
        return Some(None);
    }
    None
}

/// Simplex over non-strict `<=` constraints only. Callers must not pass strict ones.
fn solve_nonstrict(constraints: &[LinConstraint]) -> Option<Option<Vec<Rational>>> {
    let mut tab = Tableau::build(constraints)?;
    // Iteration ceiling scales with problem size; this is a *decision* budget, not a
    // soundness bound — exhausting it only yields `None`.
    let max_iter = (tab.ncols as u64 + 1) * (tab.n_constraints as u64 + 1) * 100;
    tab.solve(max_iter)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic)]
mod tests {
    use super::*;

    fn c(coeffs: &[i64], rhs: i64) -> LinConstraint {
        LinConstraint {
            strict: false,
            coeffs: coeffs.iter().map(|&x| Rational::from_i64(x)).collect(),
            rhs: Rational::from_i64(rhs),
        }
    }

    #[test]
    fn unsat_x_ge_1_and_x_le_0() {
        // x >= 1  =>  -x <= -1 ;  x <= 0  =>  x <= 0
        let cons = vec![c(&[-1], -1), c(&[1], 0)];
        match fourier_motzkin(&cons) {
            Some(FmResult::Unsat(cert)) => {
                // certificate should be [1, 1]: 1*(x>=1) + 1*(x<=0) => 0 <= -1
                assert_eq!(
                    cert.multipliers,
                    vec![Rational::from_i64(1), Rational::from_i64(1)]
                );
            }
            other => panic!("expected Unsat, got {:?}", other),
        }
    }

    #[test]
    fn sat_simple_feasible() {
        // x <= 5, x >= 0
        let cons = vec![c(&[1], 5), c(&[-1], 0)];
        assert_eq!(fourier_motzkin(&cons), Some(FmResult::Sat));
    }

    #[test]
    fn fuel_exhaustion_is_undecided() {
        // x <= 5, x >= 0: eliminating x examines two pairs (one unit each), derives one
        // row costing n + m = 1 + 2 = 3 units, and pruning charges one unit for the one
        // pair of derived rows. Six units are exactly enough. Less fuel means "could not
        // decide" (never a verdict).
        let cons = vec![c(&[1], 5), c(&[-1], 0)];
        assert_eq!(fourier_motzkin_with_fuel(&cons, 5), None);
        assert_eq!(fourier_motzkin_with_fuel(&cons, 6), Some(FmResult::Sat));
    }

    #[test]
    fn fuel_bounds_scan_with_no_sign_matched_pairs() {
        // x, y, z each appear only with nonnegative coefficients, so no pair of
        // constraints ever combines and no row is derived. The copies and the pair
        // scan still cost fuel, so a zero budget must be undecided, not Sat.
        let cons = vec![c(&[1, 0, 0], 5), c(&[0, 1, 0], 5), c(&[0, 0, 1], 5)];
        assert_eq!(fourier_motzkin_with_fuel(&cons, 0), None);
        assert_eq!(
            fourier_motzkin_with_fuel(&cons, 1_000_000),
            Some(FmResult::Sat)
        );
    }

    #[test]
    fn unsat_two_var_chain() {
        // x <= y, y <= z, z <= x - 1  => infeasible
        let cons = vec![c(&[1, -1], 0), c(&[0, 1, -1], 0), c(&[-1, 0, 1], -1)];
        assert!(matches!(fourier_motzkin(&cons), Some(FmResult::Unsat(_))));
    }

    #[test]
    fn simplex_finds_model_single_var() {
        // x <= 5, x >= 0  => feasible; model should satisfy both.
        let cons = vec![c(&[1], 5), c(&[-1], 0)];
        let model = lra_model(&cons).unwrap().unwrap();
        assert_eq!(model.len(), 1);
        assert!(model[0].cmp(Rational::from_i64(0)) != core::cmp::Ordering::Less);
        assert!(model[0].cmp(Rational::from_i64(5)) != core::cmp::Ordering::Greater);
    }

    #[test]
    fn simplex_finds_model_two_var() {
        // 0 <= x <= 10, 0 <= y <= 10, x + y <= 15
        let cons = vec![
            c(&[1, 0], 10),
            c(&[-1, 0], 0),
            c(&[0, 1], 10),
            c(&[0, -1], 0),
            c(&[1, 1], 15),
        ];
        let model = lra_model(&cons).unwrap().unwrap();
        assert_eq!(model.len(), 2);
        let x = model[0];
        let y = model[1];
        assert!(x.cmp(Rational::from_i64(0)) != core::cmp::Ordering::Less);
        assert!(x.cmp(Rational::from_i64(10)) != core::cmp::Ordering::Greater);
        assert!(y.cmp(Rational::from_i64(0)) != core::cmp::Ordering::Less);
        assert!(y.cmp(Rational::from_i64(10)) != core::cmp::Ordering::Greater);
        assert!(x.add(y).unwrap().cmp(Rational::from_i64(15)) != core::cmp::Ordering::Greater);
    }

    #[test]
    fn simplex_reports_infeasible_when_unsat() {
        // x >= 1 (-x <= -1) and x <= 0  => infeasible
        let cons = vec![c(&[-1], -1), c(&[1], 0)];
        match lra_model(&cons) {
            Some(None) => {} // expected infeasible
            other => panic!("expected Some(None), got {:?}", other),
        }
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic)]
mod strict_tests {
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

    #[test]
    fn fm_refutes_strict_bound_meeting_equal_bound() {
        // x >= 1 (-x <= -1) and x < 1: contradiction.
        let sys = vec![le(&[-1], -1), lt(&[1], 1)];
        assert!(matches!(fourier_motzkin(&sys), Some(FmResult::Unsat(_))));
    }

    #[test]
    fn fm_keeps_satisfiable_strict_system_sat() {
        // x >= 1 and x < 2.
        let sys = vec![le(&[-1], -1), lt(&[1], 2)];
        assert_eq!(fourier_motzkin(&sys), Some(FmResult::Sat));
    }

    #[test]
    fn fm_strict_combination_chain() {
        // y < x, x <= 0, y >= 0 is unsat: derives 0 < 0 through a strict step.
        // -x + y < 0 ; x <= 0 ; -y <= 0
        let sys = vec![lt(&[-1, 1], 0), le(&[1, 0], 0), le(&[0, -1], 0)];
        assert!(matches!(fourier_motzkin(&sys), Some(FmResult::Unsat(_))));
    }

    #[test]
    fn model_search_finds_point_strictly_inside_tiny_interval() {
        // 0 < x < 1e-6, a tiny open interval the plain simplex would miss unless
        // the margin is small enough.
        let eps_hi = Rational::new(1, 1_000_000).unwrap();
        let sys = vec![
            LinConstraint::lt(vec![r(-1)], r(0)),
            LinConstraint::lt(vec![r(1)], eps_hi),
        ];
        let model = match lra_model(&sys) {
            Some(Some(m)) => m,
            other => panic!("expected a model, got {other:?}"),
        };
        let x = model[0];
        assert!(x.is_positive(), "x must be > 0");
        assert!(
            x.cmp(eps_hi) == core::cmp::Ordering::Less,
            "x must be < 1e-6"
        );
    }

    #[test]
    fn model_search_is_none_for_empty_open_interval() {
        // x > 1 and x < 1 has no model; the search must not invent one.
        let sys = vec![
            LinConstraint::lt(vec![r(-1)], r(-1)),
            LinConstraint::lt(vec![r(1)], r(1)),
        ];
        assert!(!matches!(lra_model(&sys), Some(Some(_))));
    }
}
