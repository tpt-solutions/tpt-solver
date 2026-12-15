//! Lazy DPLL(T): a Boolean skeleton over linear-arithmetic atoms, decided by the CDCL
//! engine together with [`LinearTheory`].
//!
//! Each round the SAT engine proposes a complete assignment. The theory checks it:
//!
//! * **Consistent, all integral (or real mode):** SAT. The model goes to the kernel.
//! * **Consistent, a variable is fractional (integer mode):** first a Gomory cut is
//!   tried. It is a Chvátal–Gomory cut from the tableau row of the fractional
//!   coordinate, and it is added with a clause and a certificate of its multipliers.
//!   When no cut is available, branch and bound adds a new atom `w <= floor(v)` with
//!   no clause, so the SAT engine chooses either `w <= floor(v)` or, through the
//!   tightened negation, `w >= floor(v) + 1`.
//! * **Conflict:** the blocking clause "not all of these literals" is added together
//!   with its Farkas certificate. The kernel re-checks each lemma.
//!
//! In integer mode the theory works over the split coordinates: each variable `x` is
//! `w_j − w_{n+j}` with `w >= 0`, and every atom is rewritten over `w`. The model and
//! the atoms in [`DptOutcome`] are in that split space, and [`project`] maps a model
//! back to the variables.
//! * **UNSAT:** the SAT engine refutes the clauses and the lemmas.
//!
//! Every lemma is valid over the theory's semantics (rational, or integer with
//! tightening), so an UNSAT answer is sound. The rounds are bounded by
//! [`MAX_ROUNDS`], so unbounded integer problems may return `Unknown` where branch and
//! bound does not terminate.

use crate::engine::SolveResult;
use crate::lra::{FarkasCertificate, LinConstraint};
use crate::rational::Rational;
use crate::sat::IncrementalSat;
use crate::theory::{LinearTheory, Theory, TheoryCheck};
use alloc::vec;
use alloc::vec::Vec;

/// Most lazy-loop rounds (SAT calls) before giving up with `Unknown`.
pub const MAX_ROUNDS: usize = 10_000;

/// An atom: the SAT variable that stands for it, and its constraint as a positive
/// literal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TheoryAtom {
    /// The 1-based SAT variable of this atom.
    pub var: i32,
    /// The constraint asserted when the variable is true.
    pub constraint: LinConstraint,
}

/// A problem for the lazy loop.
#[derive(Clone, Debug)]
pub struct DptProblem {
    /// Number of SAT variables; literals range over `1..=var_count`.
    pub var_count: u32,
    /// The Boolean skeleton and any hard clauses.
    pub clauses: Vec<Vec<i32>>,
    /// The theory atoms. Each constraint has `n_theory_vars` coefficients.
    pub atoms: Vec<TheoryAtom>,
    /// Number of theory variables.
    pub n_theory_vars: usize,
    /// `true` when every theory variable is an integer.
    pub int_mode: bool,
}

/// A theory lemma: a clause over atom variables, with the certificate that justifies it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lemma {
    /// The clause over atom variables.
    pub clause: Vec<i32>,
    /// The certificate that the kernel re-checks.
    pub cert: LemmaCert,
}

/// The certificate of a theory lemma.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LemmaCert {
    /// A blocking clause from a conflict. `cert.multipliers[i]` belongs to the theory
    /// literal that `clause[i]` negates, so the certificate is aligned with the clause.
    Farkas(FarkasCertificate),
    /// A Gomory cut, justified by the multipliers over the asserted literals.
    Gomory(GomoryCertificate),
}

/// The certificate of a Gomory cut lemma. The kernel recomputes the cut from the
/// multipliers, as in [`gomory_constraint`](crate::theory::gomory_constraint).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GomoryCertificate {
    /// Every asserted literal of the derivation, as the SAT literal that asserted it,
    /// with its multiplier. A literal with a non-integral multiplier must be negated in
    /// the lemma's clause.
    pub premises: Vec<(i32, Rational)>,
    /// The SAT variable of the cut atom. The clause contains it positively.
    pub cut: i32,
}

/// The result of the lazy loop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DptOutcome {
    /// A model: one Boolean per SAT variable (`bools[v - 1]` is variable `v`) and one
    /// value per theory variable.
    Sat {
        /// Boolean values, indexed by `variable - 1`.
        bools: Vec<bool>,
        /// Theory values, one per theory variable. In integer mode these are the
        /// non-negative split coordinates; see [`project`].
        values: Vec<Rational>,
        /// Every atom the loop used: the problem's atoms, then the split atoms.
        atoms: Vec<TheoryAtom>,
    },
    /// The clauses plus the lemmas are unsatisfiable. `var_count` covers any split
    /// atoms the loop added.
    Unsat {
        /// The theory lemmas, in the order they were learnt.
        lemmas: Vec<Lemma>,
        /// SAT variable count, including split atoms.
        var_count: u32,
        /// Every atom the lemmas may mention: the problem's atoms, then the split
        /// atoms and the non-negativity atoms. The kernel must see all of them to check
        /// the lemmas.
        atoms: Vec<TheoryAtom>,
        /// Unit clauses the loop added itself, forcing the non-negativity atoms true.
        /// The refutation must include them, along with the problem's clauses.
        extra_clauses: Vec<Vec<i32>>,
    },
    /// The budget ran out, or the theory could not decide.
    Unknown,
}

/// Runs the lazy DPLL(T) loop. `fuel` bounds each SAT call and each theory check.
pub fn solve(problem: &DptProblem, fuel: u64) -> DptOutcome {
    let n = problem.n_theory_vars;
    let int_mode = problem.int_mode;
    let width = if int_mode { 2 * n } else { n };
    let mut theory_atoms: Vec<TheoryAtom> = problem
        .atoms
        .iter()
        .map(|a| TheoryAtom {
            var: a.var,
            constraint: to_theory_space(&a.constraint, n, int_mode),
        })
        .collect();
    // In integer mode each split coordinate is non-negative. That is an atom of its own,
    // `-w_k <= 0`, forced true by a unit clause. Making it an atom lets Farkas
    // certificates use it, and the kernel checks it like any other atom.
    let mut var_count = problem.var_count;
    let mut extra_clauses: Vec<Vec<i32>> = Vec::new();
    if int_mode {
        for k in 0..width {
            let Some(next) = var_count.checked_add(1) else {
                return DptOutcome::Unknown;
            };
            var_count = next;
            let mut coeffs = vec![Rational::zero(); width];
            coeffs[k] = Rational::from_i64(-1);
            theory_atoms.push(TheoryAtom {
                var: var_count as i32,
                constraint: LinConstraint::le(coeffs, Rational::zero()),
            });
            extra_clauses.push(vec![var_count as i32]);
        }
    }
    let mut sat = IncrementalSat::new(var_count);
    for clause in problem.clauses.iter().chain(&extra_clauses) {
        if !sat.add_clause(clause) {
            // The clauses are unsatisfiable on their own; the empty lemma set is
            // enough for the kernel to re-derive it.
            return DptOutcome::Unsat {
                lemmas: Vec::new(),
                var_count,
                atoms: theory_atoms,
                extra_clauses,
            };
        }
    }

    let mut theory = LinearTheory::new(width, int_mode);
    let mut atom_vars: Vec<i32> = Vec::with_capacity(theory_atoms.len());
    let mut all_atoms: Vec<TheoryAtom> = theory_atoms.clone();
    for atom in &theory_atoms {
        theory.add_atom(atom.constraint.clone());
        atom_vars.push(atom.var);
    }

    let mut lemmas: Vec<Lemma> = Vec::new();
    for _round in 0..MAX_ROUNDS {
        let answer = sat.solve_assuming(&[], fuel);
        match answer.result {
            SolveResult::Unsat => {
                return DptOutcome::Unsat {
                    lemmas,
                    var_count,
                    atoms: all_atoms,
                    extra_clauses: extra_clauses.clone(),
                }
            }
            SolveResult::Unknown => return DptOutcome::Unknown,
            SolveResult::Sat => {}
        }
        let Some(bools) = answer.model else {
            return DptOutcome::Unknown;
        };

        theory.backtrack(0);
        let mut complete = true;
        for (index, &var) in atom_vars.iter().enumerate() {
            let Some(value) = usize::try_from(var - 1).ok().and_then(|i| bools.get(i)) else {
                complete = false;
                break;
            };
            theory.assert_lit(index, *value);
        }
        if !complete {
            return DptOutcome::Unknown;
        }

        let tc = theory.check(fuel);
        match tc {
            TheoryCheck::Consistent(values) => match fractional(&values, problem.int_mode) {
                None => {
                    return DptOutcome::Sat {
                        bools,
                        values,
                        atoms: all_atoms,
                    }
                }
                Some((j, floor)) => {
                    // Gomory first. The cut is a new atom with a clause that forces it
                    // true whenever the asserted premises hold. It is violated at the
                    // current vertex, so the next round moves on.
                    if let Some(cut) = theory.gomory_cut() {
                        let Some(next) = var_count.checked_add(1) else {
                            return DptOutcome::Unknown;
                        };
                        var_count = next;
                        sat.ensure_vars(var_count);
                        let cut_var = var_count as i32;
                        let mut clause = Vec::with_capacity(cut.entries.len() + 1);
                        let mut premises = Vec::with_capacity(cut.entries.len());
                        for &((index, positive), mu) in &cut.entries {
                            let v = atom_vars[index];
                            let asserted = if positive { v } else { -v };
                            if !mu.is_integer() {
                                clause.push(-asserted);
                            }
                            premises.push((asserted, mu));
                        }
                        clause.push(cut_var);
                        all_atoms.push(TheoryAtom {
                            var: cut_var,
                            constraint: cut.constraint.clone(),
                        });
                        theory.add_atom(cut.constraint);
                        atom_vars.push(cut_var);
                        let accepted = sat.add_clause(&clause);
                        lemmas.push(Lemma {
                            clause,
                            cert: LemmaCert::Gomory(GomoryCertificate {
                                premises,
                                cut: cut_var,
                            }),
                        });
                        if !accepted {
                            return DptOutcome::Unsat {
                                lemmas,
                                var_count,
                                atoms: all_atoms,
                                extra_clauses: extra_clauses.clone(),
                            };
                        }
                        continue;
                    }
                    // Branch and bound: a new atom `w_j <= floor`, chosen by the SAT
                    // engine with no clause of its own.
                    let Some(next) = var_count.checked_add(1) else {
                        return DptOutcome::Unknown;
                    };
                    var_count = next;
                    sat.ensure_vars(var_count);
                    let mut coeffs = vec![Rational::zero(); width];
                    coeffs[j] = Rational::from_i64(1);
                    let Some(rhs) = Rational::new(floor, 1) else {
                        return DptOutcome::Unknown;
                    };
                    let split = LinConstraint::le(coeffs, rhs);
                    all_atoms.push(TheoryAtom {
                        var: var_count as i32,
                        constraint: split.clone(),
                    });
                    theory.add_atom(split);
                    atom_vars.push(var_count as i32);
                }
            },
            TheoryCheck::Conflict { lits, cert } => {
                let clause: Vec<i32> = lits
                    .iter()
                    .map(|&(index, positive)| {
                        let v = atom_vars[index];
                        if positive {
                            -v
                        } else {
                            v
                        }
                    })
                    .collect();
                let accepted = sat.add_clause(&clause);
                lemmas.push(Lemma {
                    clause,
                    cert: LemmaCert::Farkas(cert),
                });
                if !accepted {
                    return DptOutcome::Unsat {
                        lemmas,
                        var_count,
                        atoms: all_atoms,
                        extra_clauses: extra_clauses.clone(),
                    };
                }
            }
            TheoryCheck::Unknown => return DptOutcome::Unknown,
        }
    }
    DptOutcome::Unknown
}

/// An atom's constraint over the theory's variables. In integer mode, `c·x` over the
/// free variables becomes `c·w⁺ − c·w⁻` over the split coordinates, so the coefficient
/// vector is `[c, −c]`. Otherwise the constraint is only padded to `n` variables.
fn to_theory_space(c: &LinConstraint, n: usize, int_mode: bool) -> LinConstraint {
    let mut coeffs = c.coeffs.clone();
    coeffs.resize(n, Rational::zero());
    if int_mode {
        let negated: Vec<Rational> = coeffs.iter().map(|x| x.neg()).collect();
        coeffs.extend(negated);
    }
    LinConstraint {
        coeffs,
        rhs: c.rhs,
        strict: c.strict,
    }
}

/// The values of the original `n` variables, from a model in the theory's space. In
/// integer mode `x_j = w_j − w_{n+j}`. `None` on overflow.
pub fn project(values: &[Rational], n: usize, int_mode: bool) -> Option<Vec<Rational>> {
    if !int_mode {
        return Some(values.iter().take(n).copied().collect());
    }
    (0..n)
        .map(|j| {
            let pos = *values.get(j)?;
            let neg = *values.get(n + j)?;
            pos.add(neg.neg())
        })
        .collect()
}

/// The first theory variable with a fractional value, with the floor of that value.
/// Only checked in integer mode.
fn fractional(values: &[Rational], int_mode: bool) -> Option<(usize, i128)> {
    if !int_mode {
        return None;
    }
    values.iter().enumerate().find_map(|(j, v)| {
        if v.is_integer() {
            None
        } else {
            Some((j, v.floor()?.num()?))
        }
    })
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic)]
mod tests {
    use super::*;

    fn r(n: i64) -> Rational {
        Rational::from_i64(n)
    }

    fn atom(var: i32, coeffs: &[i64], rhs: i64, strict: bool) -> TheoryAtom {
        let coeffs = coeffs.iter().map(|&c| r(c)).collect();
        let constraint = if strict {
            LinConstraint::lt(coeffs, r(rhs))
        } else {
            LinConstraint::le(coeffs, r(rhs))
        };
        TheoryAtom { var, constraint }
    }

    fn problem(
        var_count: u32,
        clauses: Vec<Vec<i32>>,
        atoms: Vec<TheoryAtom>,
        n: usize,
        int_mode: bool,
    ) -> DptProblem {
        DptProblem {
            var_count,
            clauses,
            atoms,
            n_theory_vars: n,
            int_mode,
        }
    }

    #[test]
    fn integer_gap_is_unsat_and_real_is_sat() {
        // 0 < x < 1 with atoms 1: x < 1 and 2: -x < 0, both forced true.
        let atoms = vec![atom(1, &[1], 1, true), atom(2, &[-1], 0, true)];
        let clauses = vec![vec![1], vec![2]];
        let int = problem(2, clauses.clone(), atoms.clone(), 1, true);
        assert!(matches!(solve(&int, 1_000_000), DptOutcome::Unsat { .. }));
        let real = problem(2, clauses, atoms, 1, false);
        assert!(matches!(solve(&real, 1_000_000), DptOutcome::Sat { .. }));
    }

    #[test]
    fn parity_equation_is_unsat_over_integers() {
        // 2x = 1, written as 2x <= 1 and -2x <= -1.
        let atoms = vec![atom(1, &[2], 1, false), atom(2, &[-2], -1, false)];
        let clauses = vec![vec![1], vec![2]];
        let int = problem(2, clauses.clone(), atoms.clone(), 1, true);
        assert!(matches!(solve(&int, 1_000_000), DptOutcome::Unsat { .. }));
        let real = problem(2, clauses, atoms, 1, false);
        assert!(matches!(solve(&real, 1_000_000), DptOutcome::Sat { .. }));
    }

    #[test]
    fn disjunction_forces_a_split_that_is_unsat() {
        // (x <= 0 or x >= 5) and 1 <= x <= 4. Atoms: 1: x <= 0, 2: -x <= -5,
        // 3: -x <= -1, 4: x <= 4. Clauses: (1 or 2), (3), (4).
        let atoms = vec![
            atom(1, &[1], 0, false),
            atom(2, &[-1], -5, false),
            atom(3, &[-1], -1, false),
            atom(4, &[1], 4, false),
        ];
        let clauses = vec![vec![1, 2], vec![3], vec![4]];
        let p = problem(4, clauses, atoms, 1, true);
        assert!(matches!(solve(&p, 1_000_000), DptOutcome::Unsat { .. }));
    }

    #[test]
    fn integer_model_is_integral() {
        // 3x + 3y <= 4, x >= 1 and y >= 0. Integer models exist (x=1, y=0).
        let atoms = vec![
            atom(1, &[3, 3], 4, false),
            atom(2, &[-1, 0], -1, false),
            atom(3, &[0, -1], 0, false),
        ];
        let clauses = vec![vec![1], vec![2], vec![3]];
        let p = problem(3, clauses, atoms, 2, true);
        match solve(&p, 1_000_000) {
            DptOutcome::Sat { values, .. } => {
                assert!(values.iter().all(|v| v.is_integer()));
            }
            other => panic!("expected a model, got {other:?}"),
        }
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic)]
mod gomory_loop_tests {
    use super::*;
    use alloc::vec;

    fn lcg(seed: &mut u64) -> u64 {
        *seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        *seed >> 33
    }

    fn pick(seed: &mut u64, lo: i64, hi: i64) -> i64 {
        lo + (lcg(seed) % u64::try_from(hi - lo + 1).unwrap()) as i64
    }

    #[test]
    fn random_integer_systems_agree_with_brute_force_and_gomory_fires() {
        // Each system is a conjunction of random constraints over two integers, with a
        // box `-6 <= x, y <= 6` so that the box is exhaustive. Every atom is forced true.
        let mut seed = 0x5eed_u64;
        let mut gomory_lemmas = 0_usize;
        for _ in 0..300 {
            let mut specs: Vec<(Vec<i64>, i64)> = vec![
                (vec![1, 0], 6),
                (vec![-1, 0], 6),
                (vec![0, 1], 6),
                (vec![0, -1], 6),
            ];
            for _ in 0..pick(&mut seed, 1, 4) {
                let a = pick(&mut seed, -3, 3);
                let b = pick(&mut seed, -3, 3);
                specs.push((vec![a, b], pick(&mut seed, -5, 5)));
            }
            let atoms: Vec<TheoryAtom> = specs
                .iter()
                .enumerate()
                .map(|(i, (c, b))| TheoryAtom {
                    var: i as i32 + 1,
                    constraint: LinConstraint::le(
                        c.iter().map(|&x| Rational::from_i64(x)).collect(),
                        Rational::from_i64(*b),
                    ),
                })
                .collect();
            let clauses: Vec<Vec<i32>> = (1..=specs.len() as i32).map(|v| vec![v]).collect();
            let problem = DptProblem {
                var_count: specs.len() as u32,
                clauses,
                atoms,
                n_theory_vars: 2,
                int_mode: true,
            };
            let brute = (-6..=6_i64).any(|x| {
                (-6..=6_i64).any(|y| specs.iter().all(|(c, b)| c[0] * x + c[1] * y <= *b))
            });
            match solve(&problem, 1_000_000) {
                DptOutcome::Sat { values, .. } => {
                    assert!(brute, "SAT on a system with no integer point");
                    let xs = project(&values, 2, true).unwrap();
                    assert!(values.iter().all(|v| v.is_integer() && !v.is_negative()));
                    let (x, y) = (
                        xs[0].num().unwrap_or_default() as i64,
                        xs[1].num().unwrap_or_default() as i64,
                    );
                    assert!(
                        specs.iter().all(|(c, b)| c[0] * x + c[1] * y <= *b),
                        "model {x},{y} violates a constraint"
                    );
                }
                DptOutcome::Unsat { lemmas, .. } => {
                    assert!(!brute, "UNSAT on a system with an integer point");
                    gomory_lemmas += lemmas
                        .iter()
                        .filter(|l| matches!(l.cert, LemmaCert::Gomory(_)))
                        .count();
                }
                DptOutcome::Unknown => panic!("undecided on a small system"),
            }
        }
        assert!(gomory_lemmas > 0, "no Gomory cut lemma was ever learnt");
    }
}
