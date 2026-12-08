# tpt-solver-core

The **untrusted** search engine of the [tpt-solver](https://github.com/tpt-solutions/tpt-solver)
suite. It contains a CDCL SAT solver, a bit-vector bit-blaster, a QF_AX array engine, and
linear real arithmetic (Fourier–Motzkin and Simplex), all written with no runtime
dependencies so the code stays small and reproducible.

Every answer this crate gives is a *claim*, not a fact. The companion
[`tpt-solver-check`](https://github.com/tpt-solutions/tpt-solver/tree/master/tpt-solver-check)
kernel revalidates each claim against the original problem, and only an `Accept` verdict
should be trusted.

Dual licensed under **MIT or Apache-2.0**, at your option. Copyright (c) 2026 TPT Solutions.

## Contents

- [Why this crate is untrusted](#why-this-crate-is-untrusted)
- [Theory coverage](#theory-coverage)
- [Quick start](#quick-start)
- [Incremental solving](#incremental-solving)
- [Fuel and cancellation](#fuel-and-cancellation)
- [Cargo features](#cargo-features)
- [Design constraints](#design-constraints)
- [Modules](#modules)
- [Testing](#testing)
- [Limitations](#limitations)
- [Minimum supported Rust version](#minimum-supported-rust-version)
- [Status and versioning](#status-and-versioning)
- [Changelog](#changelog)
- [Contributing](#contributing)
- [License](#license)

## Why this crate is untrusted

Instead of asking one large, performance-critical crate to be both fast *and* formally
proven, tpt-solver isolates trust in a small checker and lets this engine be as complex and
fast as it needs to be. This is the same principle behind LCF-style proof assistants, and
behind SAT competitions, which certify solver output with DRAT/LRAT proofs checked by a
separate tool.

So this crate may be wrong, but it should be *honest*. When it cannot guarantee an answer
it returns `Unknown` (through the fuel system) rather than guessing, panicking, or looping
forever. Do not treat a `Sat` or `Unsat` from this crate as final until the checker has
accepted it.

## Theory coverage

| Theory | Entry point | Evidence returned | Checked by (`tpt-solver-check`) |
|--------|-------------|-------------------|----------------------------------|
| Propositional CNF | `sat::solve_cnf` | Model on SAT; RUP-style learned-clause proof on UNSAT | `sat::check_model`, `lrat::check_proof` |
| QF_LRA (linear real arithmetic) | `lra::fourier_motzkin`, `lra::fourier_motzkin_with_fuel` (UNSAT); `lra::lra_model` (SAT) | Farkas multipliers on UNSAT; rational model on SAT | `lra::check_farkas`, `lra::check_lra_model` |
| QF_BV (bit-vectors, width 1 to 128) | `bv::solve_bv`, `bv::solve_bv_formulas` (via `bv::blast_bv` / `bv::blast_formulas`) | Model on SAT; unsatisfiability certificate on UNSAT | `bv` (independent evaluator and certificate checker) |
| QF_AX (ground arrays, `select`/`store`) | `array::solve_arrays` | Congruence-closure certificate | `array` (certificate replay with the kernel's own union-find) |
| Incremental SAT and BV (`sat::IncrementalSat`, `bv::IncrementalBv`) | `add_clause`, `solve_assuming`; `push_scope`, `pop_scope`, `check` | Model on SAT; failed assumptions on UNSAT (BV also gives a one-shot certificate for the failed set) | The one-shot checks, on the failed set |

Bit-vector and array problems are reduced to the same CDCL engine as CNF, so their proofs
are checked by the same propositional machinery.

The bit-vector operators are addition, multiplication, unsigned division and remainder,
signed comparison, and shifts by a constant or a variable amount. The `bv_ops` module builds
rotates, extensions, overflow predicates, and signed division, remainder and modulo from
them.

## Quick start

```toml
[dependencies]
tpt-solver-core = "0.1"
```

Solve a small CNF with a fuel budget:

```rust
use tpt_solver_core::engine::SolveResult;
use tpt_solver_core::sat::solve_cnf;

// (x1 ∨ x2) ∧ (¬x1 ∨ x3) ∧ (¬x2 ∨ x3) ∧ ¬x3
let clauses = vec![vec![1, 2], vec![-1, 3], vec![-2, 3], vec![-3]];

let answer = solve_cnf(3, &clauses, 1_000_000);
match answer.result {
    SolveResult::Sat => println!("claimed satisfiable, model = {:?}", answer.model),
    SolveResult::Unsat => println!("claimed unsatisfiable, proof steps = {}", answer.proof.len()),
    SolveResult::Unknown => println!("ran out of fuel"),
}
```

Clauses use DIMACS literals: `i` for variable `i` and `-i` for its negation, with variables
numbered from `1` to `n_vars`. `solve_cnf` returns a `SatAnswer` holding the claim, the
model (`Some` only on `Sat`), and the proof (learned clauses in derivation order, ending in
the empty clause on `Unsat`).

To verify the answer, pass it to `tpt-solver-check`, or use the `tpt-solver` crate, whose
`reference::solve_and_check_cdcl` runs the solve and the check together.

## Incremental solving

`sat::IncrementalSat` and `bv::IncrementalBv` keep their clauses and learnt clauses between
queries, so a sequence of checks under different assumptions shares its work. An `Unsat`
answer names the assumptions that failed. Those, together with the clauses, are
unsatisfiable. The incremental BV solver also gives a certificate for them, which the
checker validates the same way as a one-shot answer.

## Fuel and cancellation

Every loop in the engine consumes *fuel*, a step budget passed as a `u64`. When fuel runs
out the engine returns `SolveResult::Unknown`. Nothing loops without bound, so a hard
instance costs at most the budget you give it.

`cancel::Cancel` is a cooperative flag, backed by `Arc<AtomicBool>`, that the engine polls
once per search step. The parallel portfolio in `tpt-solver` uses it to stop the losing
workers once one of them has an answer. Calling `Cancel::none()` gives a flag that is never
set.

## Cargo features

| Feature | Default | Meaning |
|---------|---------|---------|
| `std` | on | Lifts the `no_std` restriction. Only needed for `std`-only dev tooling such as `proptest`. |
| `loom` | off | Enables `cfg(loom)` and pulls in the `loom` model checker, which exhaustively checks the interleavings of `cancel::Cancel`. |

With default features the crate has no runtime dependencies.

## Design constraints

- **`no_std` + `alloc`, zero runtime dependencies** by default. A normal build pulls in no
  third-party crates. The crate builds for `wasm32-unknown-unknown`, and CI checks this.
- **`#![deny(clippy::unwrap_used, clippy::panic)]`.** The engine must not panic or unwrap on
  a fallible path. Failure is reported as `Result`/`Option` or as `Unknown`.
- **Exact arithmetic.** Linear arithmetic uses the crate's own `i128`-backed `Rational`.
  It is differentially fuzzed against `num-rational` as a dev-dependency-only oracle, so
  the oracle never becomes a runtime dependency.
- **Bounded memory.** Clause storage uses an arena and a trail stack, which gives O(1)
  backtracking to a saved point.
- **Typed identifiers.** `VarId` and `ClauseId` are `NonZeroU32` newtypes. Session-tagged
  phantom types stop IDs from one incremental `push`/`pop` session being reused in another.

## Modules

| Module | Responsibility |
|--------|----------------|
| `ir` | Unified intermediate representation: `VarId`/`ClauseId`/`Lit` newtypes, session-tagged phantom types, and the typestate `Solver<Solving>` vs `Solver<Model>`. |
| `rational` | The `i128`-backed exact `Rational` used by the arithmetic theories. |
| `fuel` | The fuel accounting that bounds every loop. |
| `memory` | Arena and trail-stack memory for O(1) backtracking. |
| `cancel` | Cooperative cancellation flag, polled once per search step. |
| `sat` | CDCL engine: two-watched literals, VSIDS, restarts, clause deletion, first-UIP analysis, and proof emission (`solve_cnf`, `SatAnswer`). `IncrementalSat` keeps clauses and learnt clauses across solves under assumptions. |
| `lra` | QF_LRA: Fourier–Motzkin for UNSAT with Farkas certificates, and a two-phase Simplex (`lra_model`) for model extraction. |
| `bv` | QF_BV: word-level terms over widths 1 to 128, a Boolean formula layer, and eager bit-blasting onto the CDCL engine. Includes add, multiply, unsigned division and remainder, signed comparison, and shifts by a constant or a variable amount. `IncrementalBv` adds `push`/`pop` scopes and checks under assumptions. |
| `bv_ops` | Derived bit-vector operations built from the primitive terms: rotates, zero and sign extension, overflow predicates, and signed division, remainder and modulo. |
| `array` | QF_AX: ground positive equalities over `select`/`store`, solved by congruence closure with index case splits and Skolem witnesses. |
| `engine` | `SolveResult` (`Sat`/`Unsat`/`Unknown`) and the orchestration types that tie the theories together. |
| `kani_harnesses` | Kani proof harnesses, compiled only under `cfg(kani)`, for fuel, literal packing, and trail/arena backtracking. |

## Testing

```sh
cargo build -p tpt-solver-core
cargo test  -p tpt-solver-core

# Model-check the cancellation flag's concurrency under loom:
RUSTFLAGS="--cfg loom" cargo test -p tpt-solver-core --release --features loom --test loom_cancel -- --test-threads=1

# Prove the fuel, literal-packing and backtracking harnesses (needs the Kani toolchain; the scheduled `weekly.yml` job runs it):
cargo kani -p tpt-solver-core
```

The test suite includes:

- **Property tests** (`proptest`) for the bounded linear-arithmetic invariants: fuel
  accounting, arena and trail offset arithmetic, and literal packing.
- **Differential tests** of `Rational` against `num-rational`.
- **Regression seeds** in `proptest-regressions/`, which replay failures found earlier.
- **Kani proofs** of the bounded properties above.
- **Loom** interleaving tests of `cancel::Cancel`.
- **Incremental and derived-operation tests** (`incremental_sat`, `bv_incremental`, `bv_ops`,
  `bv_division`): each answer is checked against the one-shot solver, and the derived
  operations are checked against integer semantics at small widths.

Fuzzing of the parsers that feed this crate lives in the `fuzz/` directory of the repository.

## Limitations

- **No parsing and no proof file formats.** Input parsers, the CLI, and the DRAT/LRAT text
  formats are in the `tpt-solver` crate.
- **Bit-vector width is capped at 128 bits**, which is the width of a `u128` word.
- **Arrays are QF_AX ground problems only**: positive equalities over `select` and `store`.
  There are no quantifiers and no extensionality beyond what the engine can derive.
- **Linear arithmetic is over the reals only.** There is no integer reasoning.
- **Fourier–Motzkin is bounded by fuel**, so large systems can give `Unknown` where a
  complete procedure would finish.
- **Proofs are checked by unit propagation.** The LRAT hint lists are recorded, but the
  checker re-derives each step rather than validating hints, so hint-validated LRAT is not
  yet implemented.

## Minimum supported Rust version

The MSRV is **Rust 1.85**, set in the workspace `Cargo.toml` and enforced by the CI job
"cargo check on the declared MSRV".

## Status and versioning

This crate is at version `0.1.0` and the API is not yet stable. Until 1.0, minor releases may
make breaking changes, and each one will be recorded in the [changelog](#changelog). The
crate has not yet been published to crates.io, and the release process runs a
`cargo publish --dry-run` check in CI.

## Changelog

Changes are recorded in [CHANGELOG.md](https://github.com/tpt-solutions/tpt-solver/blob/master/tpt-solver-core/CHANGELOG.md),
which follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Workspace-wide
changes are also listed in the
[root changelog](https://github.com/tpt-solutions/tpt-solver/blob/master/CHANGELOG.md).

## Contributing

Contributions are handled through GitHub issues. Please report a wrong answer, a crash, or
a result the checker rejected, or suggest a feature. See
[CONTRIBUTING.md](https://github.com/tpt-solutions/tpt-solver/blob/master/CONTRIBUTING.md).

## License

Licensed under either of

* Apache License, Version 2.0 ([LICENSE-APACHE](https://github.com/tpt-solutions/tpt-solver/blob/master/tpt-solver-core/LICENSE-APACHE))
* MIT license ([LICENSE-MIT](https://github.com/tpt-solutions/tpt-solver/blob/master/tpt-solver-core/LICENSE-MIT))

at your option.
