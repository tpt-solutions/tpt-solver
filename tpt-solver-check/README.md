# tpt-solver-check

The **trusted kernel** of the [tpt-solver](https://github.com/tpt-solutions/tpt-solver) suite.
It is a small, self-contained crate that revalidates every answer from the untrusted
[`tpt-solver-core`](https://github.com/tpt-solutions/tpt-solver/tree/master/tpt-solver-core)
engine, using only the original problem and the evidence the engine returned.

Its job is to decide whether an answer is *right*, not to find one. Because the checker
does far less work than the solver, it is simple enough to audit, and it is the only code
whose correctness the suite's answers depend on.

Dual licensed under **MIT or Apache-2.0**, at your option. Copyright (c) 2026 TPT Solutions.

## Contents

- [Why a separate checker](#why-a-separate-checker)
- [The three-way outcome](#the-three-way-outcome)
- [What is checked](#what-is-checked)
- [Quick start](#quick-start)
- [Modules](#modules)
- [Trust boundary and limitations](#trust-boundary-and-limitations)
- [Cargo features](#cargo-features)
- [Design constraints](#design-constraints)
- [Testing](#testing)
- [Minimum supported Rust version](#minimum-supported-rust-version)
- [Status and versioning](#status-and-versioning)
- [Changelog](#changelog)
- [Contributing](#contributing)
- [License](#license)

## Why a separate checker

The engine is written for speed and is allowed to be complicated, so it can be wrong. The
checker is written for clarity. It is `no_std` with `alloc` and has zero dependencies, and
it never trusts the engine. Every answer is checked against the original problem:

- **SAT** answers are checked by substituting the returned assignment into the formula and
  confirming that every clause contains a true literal. This check is cheap and catches most
  wrong-SAT bugs.
- **UNSAT** answers are checked by replaying the certificate. For propositional problems the
  checker re-derives each learned clause by unit propagation (RUP). For linear real
  arithmetic it checks Farkas multipliers coefficient by coefficient. For bit-vectors and
  arrays it runs its own independently written evaluator and certificate replay.

## The three-way outcome

Every check returns an `outcome::Outcome`, never a bare `bool`:

| Outcome | Meaning | What to do |
|---------|---------|------------|
| `Accept` | The checker reproduced and validated the claim. | Trust the answer. |
| `Reject` | The certificate is well formed but does not establish the claim. | Treat as an engine bug and report it. |
| `Inconclusive` | The checker could not reach a verdict: fuel ran out, the certificate was malformed or truncated, the model was too short, or the theory is unsupported. | Do not trust the answer. This is not evidence of an engine bug. |

Keeping `Reject` and `Inconclusive` apart means a real solver bug is never confused with a
resource limit in the checker. Only `Accept` may be trusted.

## What is checked

| Claim | Module | Check performed |
|-------|--------|-----------------|
| SAT, propositional | `sat` | `check_model` substitutes the model into the CNF. |
| UNSAT, propositional | `lrat` | `check_proof` and `check_rup` re-derive each step by unit propagation. |
| SAT, linear real arithmetic | `lra` | `check_lra_model` substitutes a rational model. |
| UNSAT, linear real arithmetic | `lra` | `check_farkas` validates nonnegative multipliers whose combination yields a contradiction. |
| SAT and UNSAT, bit-vectors | `bv` | An independently written evaluator, and replay of the certificate through the RUP core. |
| SAT and UNSAT, arrays (QF_AX) | `array` | Congruence-closure replay, with the kernel's own union-find deciding each axiom precondition. |

## Quick start

```toml
[dependencies]
tpt-solver-check = "0.1"
tpt-solver-core = "0.1"
```

Check a SAT model against its formula:

```rust
use tpt_solver_check::outcome::Outcome;
use tpt_solver_check::sat::{check_model, Cnf, Model};
use tpt_solver_core::ir::{Lit, VarId};

// (x1 ∨ x2) ∧ ¬x2, with the claimed model x1 = true, x2 = false.
let x1 = VarId::new(1).expect("variable indices are nonzero");
let x2 = VarId::new(2).expect("variable indices are nonzero");

let cnf = Cnf::new(vec![
    vec![Lit::new(x1, true), Lit::new(x2, true)],
    vec![Lit::new(x2, false)],
]);
let model = Model::from_lits(vec![Lit::new(x1, true), Lit::new(x2, false)]);

assert_eq!(check_model(&cnf, &model, 2), Outcome::Accept);
```

To check an UNSAT answer end to end, use the `tpt-solver` crate. Its `reference` module runs
the engine and then the checker, and returns the verdict alongside the claim.

## Modules

| Module | Responsibility |
|--------|----------------|
| `outcome` | The three-way `Outcome` (`Accept`, `Reject`, `Inconclusive`). |
| `sat` | `Cnf` and `Model` types, and `check_model` for the SAT model recheck. |
| `lrat` | `LratProof` and `check_proof`, which validate UNSAT proofs by RUP re-derivation. |
| `lra` | `check_farkas` for UNSAT certificates and `check_lra_model` for SAT models. |
| `bv` | Independent bit-vector evaluator and UNSAT certificate checker, reusing the RUP core. |
| `array` | Congruence-closure certificate replay for QF_AX. |
| `kani_harnesses` | Kani proof harnesses, compiled only under `cfg(kani)`. |

## Trust boundary and limitations

- **Shared types come from `tpt-solver-core`.** The checker imports the `ir` literal types
  (`Lit`, `VarId`), the exact `Rational`, and the array certificate types (`AxCertificate`,
  `ConcreteArray`, and related types). These are the shared vocabulary of the two crates, so
  a bug in one of them would affect both sides. The differential and property tests in the
  suite cover them.
- **LRAT hints are not validated.** Each step is re-derived by unit propagation, and the
  hint list is ignored. This is sound, but a hint-validated LRAT checker is not yet
  implemented.
- **Short models are `Inconclusive`, never zero-padded.** If a model does not mention every
  variable it needs, the checker refuses to guess the missing values.
- **The checker has no fuel of its own.** Its replay is bounded by the size of the
  certificate it is given, so the cost of a check grows with the proof.

## Cargo features

| Feature | Default | Meaning |
|---------|---------|---------|
| `std` | on | Lifts the `no_std` restriction. Only needed for `std`-only dev tooling. |

## Design constraints

- **`no_std` + `alloc`, zero dependencies** (other than the `tpt-solver-core` types above).
- **`#![deny(clippy::unwrap_used, clippy::panic)]`.** A malformed certificate can cause an
  `Inconclusive` but never a panic.
- **Overflow-checked arithmetic.** Exact-rational overflow is reported as `Inconclusive`
  rather than wrapping.
- **Builds for `wasm32-unknown-unknown`**, which CI verifies.

## Testing

```sh
cargo build -p tpt-solver-check
cargo test  -p tpt-solver-check

# Prove the checker's harnesses (needs the Kani toolchain):
cargo kani -p tpt-solver-check
```

The tests cover malformed and truncated certificates, which must not be accepted, and
exhaustive checks of the bit-vector evaluator on small widths. Kani harnesses prove
properties of the replay code.

## Minimum supported Rust version

The MSRV is **Rust 1.85**, set in the workspace `Cargo.toml` and enforced by CI.

## Status and versioning

This crate is at version `0.1.0` and the API is not yet stable. Until 1.0, minor releases may
make breaking changes, and each one will be recorded in the [changelog](#changelog). The
crate has not yet been published to crates.io.

## Changelog

Changes are recorded in [CHANGELOG.md](https://github.com/tpt-solutions/tpt-solver/blob/master/tpt-solver-check/CHANGELOG.md),
which follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Workspace-wide
changes are also listed in the
[root changelog](https://github.com/tpt-solutions/tpt-solver/blob/master/CHANGELOG.md).

## Contributing

Contributions are handled through GitHub issues. If the checker rejects an answer that is
actually valid, report it. That is a bug in the checker, not only a failed answer. See
[CONTRIBUTING.md](https://github.com/tpt-solutions/tpt-solver/blob/master/CONTRIBUTING.md).

## License

Licensed under either of

* Apache License, Version 2.0 ([LICENSE-APACHE](https://github.com/tpt-solutions/tpt-solver/blob/master/tpt-solver-check/LICENSE-APACHE))
* MIT license ([LICENSE-MIT](https://github.com/tpt-solutions/tpt-solver/blob/master/tpt-solver-check/LICENSE-MIT))

at your option.
