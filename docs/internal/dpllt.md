# Lazy DPLL(T) for QF_LRA and QF_LIA

Internal design note. It records the architecture review that preceded the
DPLL(T) work, the design that was implemented, and what is still open.

## Architecture review (before this change)

- `tpt-solver-core` has a CDCL engine (`sat.rs`) with an incremental interface
  (`IncrementalSat`), a Simplex/Fourier–Motzkin pair for LRA (`lra.rs`), and
  bit-blasting for BV (`bv.rs`).
- `tpt-solver-check` is the trusted kernel. It checks LRAT proofs, Farkas
  certificates, and models.
- The SMT-LIB2 front end lowered only conjunctions of linear comparisons to LRA
  (`Script::to_lra`). Disjunctions were rejected. The Tseitin encoder
  (`Script::to_cnf`) handled Boolean structure but refused arithmetic atoms.
- `Int` was parsed as `Real`, so an integer problem could get a rational answer
  (for example `0 < x < 1` looked satisfiable).

## Design

The theory interface is `tpt_solver_core::theory::Theory`:
`assert_lit`, `propagate`, `check`, `trail_len`, `backtrack`. A conflict carries the
asserted literals that caused it, together with a Farkas certificate aligned to them.

The loop is `tpt_solver_core::dpllt::solve`. It is lazy: the theory is consulted only
on complete assignments.

1. The SAT engine proposes an assignment.
2. The theory asserts every atom's literal and runs `check`.
3. Consistent and integral (or real mode) gives SAT. Consistent with a fractional
   integer value first tries a Gomory cut (below). If there is none, branch and bound
   adds a new atom `w <= floor(v)` with no clause of its own, and the SAT engine
   chooses a side.
4. A conflict gives a blocking clause "not all of these literals", with its Farkas
   certificate. The clause goes back to the SAT engine.
5. Unsatisfiable clauses give UNSAT.

Integer mode tightens each literal before the rational engine sees it. A strict
`L < r` becomes `L <= r - 1`. The coefficients are divided by their gcd, with the
right-hand side rounded down. A negated non-strict literal `not (L <= r)` becomes
`-L <= -r - 1`. These are sound over the integers, and they strengthen the rational
relaxation (the GCD test).

Conflicts are minimized before explanation. Simplex decides feasibility, and
deletion removes every constraint whose removal keeps the subset infeasible. The
result goes to Fourier–Motzkin for the certificate. Fourier–Motzkin also drops rows
dominated by a tighter row with the same coefficients. Without that, the row count
grows doubly exponentially and the fuel runs out on a few variables.

## Integer domain and Gomory cuts

In integer mode the theory works over the non-negative integers. Each free integer
`x` is written as `w⁺ − w⁻` with `w⁺, w⁻ >= 0`, and each atom `c·x <= r` becomes
`[c, −c]·w <= r`. Every integer has such a split, so the answer does not change. The
model is projected back with `dpllt::project`, and the kernel checks the split
values.

Each split coordinate's non-negativity is an atom of its own, `-w_k <= 0`, forced true by
a unit clause. Those units are returned in `DptOutcome::Unsat.extra_clauses`, and the
refutation must include them. Making the bounds atoms part of the trail lets Farkas
certificates use them. Without them, a conflict that holds only over the non-negative
reals (for example `w1 + w2 <= -1`) would have no certificate, and the answer would be
`unknown`.

The vertex comes from a two-phase Simplex over the non-negative columns
(`lra::nonneg_vertex`). That gives the tableau row of each fractional coordinate.

For a fractional basic coordinate `v` with tableau row `v + Σ T_c y_c = β`, let
`mu` be the multipliers of that row over the trail's constraints. Then

- `c_k = ⌊Σ_i mu_i·A_ik⌋ − Σ_i ⌊mu_i⌋·A_ik`
- `d   = ⌊Σ_i mu_i·b_i⌋ − Σ_i ⌊mu_i⌋·b_i`

and `c·w <= d` holds at every non-negative integer point that satisfies the
constraints whose multipliers are not integral. The proof is in the doc comment of
`theory::gomory_constraint`. It holds for any rational `mu`, not only the tableau's.
The tableau supplies `mu` as the row of the basis inverse for the fractional
coordinate, and that row makes the cut violated at the vertex, so the next round
moves on.

The lemma clause says: if every premise with a non-integral multiplier holds, then
the cut holds. It is a clause over the premise literals and the new cut
atom, which is added to the atom list. The certificate lists every
trail literal with its multiplier (`dpllt::GomoryCertificate`). The kernel rebuilds
the tightened premises, recomputes `c` and `d` with its own floor, and compares them
with the cut atom (`tpt-solver-check/src/dpllt.rs`, `check_gomory_lemma`).

Branch and bound still runs when no cut is available. A cut is used only when it is
violated, so a round either adds a cut or branches.

## Certification

The kernel checks each part of an answer:

- **SAT**: every clause has a true literal. Each atom's literal holds at the returned
  values, under real semantics. In integer mode every value is integral, and for
  integral values the real reading of a negated literal equals the integer reading.
- **UNSAT**: each theory lemma passes `check_farkas`, after the kernel rebuilds the
  constraints itself, tightening them in integer mode. Then the clauses plus the
  lemmas are refuted by the existing LRAT checker, through `solve_and_check_cdcl`.

The lemma check needs every atom the lemmas mention, including the split atoms
created by branch and bound. The loop returns the complete atom list for that
reason. An earlier version returned only the input atoms, and the kernel rejected
correct answers.

## Front end

- `Script::to_dpllt` runs the Tseitin encoder with arithmetic atoms
  (`ArithState`). Equal constraints share one atom.
- `div` and `mod` by a constant use the SMT-LIB Euclidean definition. They introduce
  auxiliary variables named `!div<n>` and `!mod<n>` with definitional side
  constraints `t = c*q + r`, `0 <= r`, `r <= |c| - 1`. The side constraints are
  asserted unconditionally.
- `Script::to_lra` rejects scripts that declare `Int`, so the LRA path can no longer
  give a rational answer for an integer problem.
- Mixing `Int` and `Real` symbols is rejected.

## Open

- **Gomory cuts** are implemented for the tableau's fractional coordinates. They are
  not every cut the literature has, and no strengthening is done beyond these. Branch
  and bound still runs as the fallback. Unbounded integer problems can return
  `unknown` after `MAX_ROUNDS` rounds.
- **Theory propagation** is not done. The lazy scheme consults the theory only on
  complete assignments, so it is slower than an eager scheme on hard problems.
- **Proofs for LIA** are not exported. The kernel checks the lemmas and the final
  refutation internally, so the verdict is still `Accept`. `--emit-proof` and
  `--explain` give no certificate for these answers.
- **Mixed Int and Real** is rejected.
- **SAT-COMP and SMT-COMP runs** are unchanged. They need competition hardware.
