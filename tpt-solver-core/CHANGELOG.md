# Changelog

All notable changes to the `tpt-solver-core` crate are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added

- **Bit-vector widths up to 128 bits** (`bv`). QF_BV was widened from 64-bit to 128-bit
  words; widths `1..=128` are accepted.
- **Bit-vector multiplication**, **unsigned division and remainder**, and **signed
  comparison** in the BV core and its bit-blaster.
- **Boolean formula layer** over the BV blaster (`bv::blast_formulas`,
  `bv::solve_bv_formulas`), so BV problems can combine Boolean connectives with theory atoms.
- **QF_AX index case splits and Skolem witnesses** in the array engine (`array`), so
  arrays can be solved where an index equality is not decided up front.
- **QF_AX disequalities** with clashes that the kernel can check.
- **QF_AX model search** that tries index equalities and candidate pairs from the input
  terms, cheapest equalities first.
- **Variable-amount shifts** (`BvTerm::shl_by`, `BvTerm::lshr_by`). An amount of at least
  the width gives zero.
- **`bv_ops` module**: rotate left and right, zero and sign extension, unsigned and signed
  overflow predicates for add, subtract and multiply, and signed division, remainder and
  modulo.
- **`sat::IncrementalSat`**: a SAT solver that keeps its clauses and learnt clauses across
  calls, solves under assumptions, and reports the failed assumptions.
- **`bv::IncrementalBv`**: incremental QF_BV with `push_scope` and `pop_scope`, and checks
  under assumptions. An UNSAT answer carries a one-shot certificate for its core.

### Changed

- **Strict linear inequalities in QF_LRA are exact.**
- **Fourier–Motzkin elimination is bounded by fuel**, so a large system returns `Unknown`
  when the budget runs out.
- **Fourier–Motzkin charges fuel for row copies and pair scans**, so the budget covers
  that work too.

### Fixed

- **Unsound store walk** in the QF_AX engine (soundness).
- **QF_AX model construction** reaches a fixpoint over array classes, rather than stopping
  after a single pass.
- **Variable indices that overflow the literal packing** are rejected.

## [0.1.0] — 2026-08-31

Initial public workspace release of the three-crate `tpt-solver` suite.

### Added

- **Exact math.** A custom `i128`-backed `Rational` (`rational`) that is
  differentially fuzzed against `num-rational` as a dev-dependency-only oracle, never a
  runtime dependency.
- **Unified IR** (`ir`): `VarId(NonZeroU32)` / `ClauseId(NonZeroU32)` newtypes,
  generation/session-tagged phantom types that prevent stale-ID reuse across incremental
  push/pop, and a typestate for the solver lifecycle (`Solver<Solving>` vs `Solver<Model>`).
- **Arena + trail-stack memory** (`memory`) for O(1) backtracking and **fuel system**
  (`fuel`) bounding every loop — depletion returns `Unknown` rather than looping or
  panicking.
- **CDCL SAT engine** (`sat`): two-watched literals, VSIDS branching, restart strategy,
  clause deletion, first-UIP conflict analysis, and LRAT proof emission.
- **QF_LRA theory** (`lra`): Fourier–Motzkin (UNSAT/Farkas certificate) plus a two-phase
  Simplex `lra_model` for model extraction.
- **Bit-vector theory** (`bv`): fixed-width (≤64-bit) word-level fragment solved by eager
  bit-blasting onto the certified CDCL engine.
- **Array theory** (`array`): QF_AX ground positive equalities over `select`/`store`, solved
  by congruence closure modulo the select-over-store axioms, with ban-and-retry on
  invalidated walkthrough assumptions.
- **Cooperative cancellation** (`cancel`): the single shared mutable flag the portfolio
  introduces, polled once per search step and model-checked under `loom`.
- **Kani proof harnesses** (`kani_harnesses`, `cfg(kani)`) on fuel, literal-packing, and
  trail/arena backtracking.
- **`no_std` + `alloc`, zero runtime dependencies** by default; `#![deny(clippy::unwrap_used,
  clippy::panic)]` lint gate; `loom` and `std` features.

### Fixed

- CDCL two-watched-literal invariant corrupted by missing literal dedupe/tautology detection
  on clause literals (soundness).
- Simplex Phase-1 artificial columns re-entering the basis as if cost 0 (soundness).
- `cancel_until` shrinking the trail below the propagation head (soundness).
- `reduce_db` rebuilding watchers on already-false literals so surviving clauses were never
  revisited (soundness).
- `analyze` collecting current-level literals into the learnt clause, producing
  non-asserting clauses (soundness).
- Two further `analyze` first-UIP bugs exposed by the BV certification tests: marking
  satisfied literals `seen`, and an index-0 resolution skip that dropped a real antecedent
  literal, yielding a wrong-polarity unit clause (soundness).

[0.1.0]: https://github.com/tpt-solutions/tpt-solver/releases/tag/v0.1.0
