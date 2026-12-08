# tpt-solver

The **periphery** of the [tpt-solver](https://github.com/tpt-solutions/tpt-solver) suite. It
contains the parsers, the `tpt-solver` command-line tool, the preprocessing pass, and the glue
that connects the untrusted [`tpt-solver-core`](https://github.com/tpt-solutions/tpt-solver/tree/master/tpt-solver-core)
engine to the trusted [`tpt-solver-check`](https://github.com/tpt-solutions/tpt-solver/tree/master/tpt-solver-check)
kernel.

This is the crate you run and the crate you feed files to. Every verdict it prints has been
accepted by the checker. The engine and kernel forbid dependencies to keep the trusted
boundary small. This crate is the layer that is allowed to depend on ordinary crates such as
`clap` and `flate2`.

Dual licensed under **MIT or Apache-2.0**, at your option. Copyright (c) 2026 TPT Solutions.

## Contents

- [Features](#features)
- [Installation](#installation)
- [Command-line usage](#command-line-usage)
- [Output and exit codes](#output-and-exit-codes)
- [Library usage](#library-usage)
- [Input formats and theories](#input-formats-and-theories)
- [Modules](#modules)
- [Cargo features](#cargo-features)
- [Building and testing](#building-and-testing)
- [Documentation](#documentation)
- [Minimum supported Rust version](#minimum-supported-rust-version)
- [Status and versioning](#status-and-versioning)
- [Changelog](#changelog)
- [Contributing](#contributing)
- [License](#license)

## Features

- **Certified answers.** Each `sat`, `unsat` or `unknown` is passed through the checker before it is
  reported. A result the checker refused is reported as a refusal, not as an answer.
- **Three input formats:** DIMACS CNF, SMT-LIB2, and free-format LP-MPS. Gzip-compressed input
  is detected from its contents.
- **Theories:** propositional logic, QF_LRA, QF_BV (widths up to 128 bits), and QF_AX
  (ground arrays). SMT-LIB2 scripts may use `push` and `pop`, and a QF_BV script with several
  `check-sat` commands gets one checked answer for each. See
  [input formats and theories](#input-formats-and-theories).
- **Proof and core output.** UNSAT answers can write their checked certificate to a file, and
  can list the clauses or constraints needed for the contradiction.
- **Bounded running time.** Fuel caps the engine's steps and `--timeout` caps wall-clock
  time. Hitting either limit gives `unknown`.
- **Parallel portfolio.** `--parallel N` races N diverse CDCL workers on CNF input.
- **Machine-readable output.** Human text, JSON, and SAT-competition `s`/`v` lines.
- **Benchmark and shell support.** A `bench` subcommand writes a CSV ladder, and `completions`
  and `man` generate shell completions and a man page.
- **Preprocessing.** An in-house e-graph simplifies Boolean formulas before solving. It is
  checked by truth-table equivalence, not only by re-solving.

## Installation

There is no crates.io release yet. Build the binary from a checkout:

```sh
cargo install --path tpt-solver
```

Prebuilt binaries for Linux, macOS and Windows are attached to tagged (`v*`) GitHub Releases by
the `release` workflow.

To use the crate as a library, see [library usage](#library-usage).

## Command-line usage

```sh
tpt-solver                            # run the built-in demo
tpt-solver FILE.cnf                   # DIMACS CNF, solved by certified CDCL
tpt-solver FILE.smt2                  # SMT-LIB2 (LRA, BV, arrays, or propositional)
tpt-solver FILE.mps                   # LP-MPS, feasibility only (the objective is dropped)
tpt-solver FILE.cnf.gz                # gzip input, detected by content
tpt-solver - --format dimacs          # read standard input
tpt-solver FILE --output competition  # `s`/`v` lines, exit codes 10 (SAT), 20 (UNSAT), 0
tpt-solver FILE --output json         # one JSON object on stdout
tpt-solver FILE --emit-proof P        # on UNSAT, write the checked certificate to P
tpt-solver FILE --explain             # on UNSAT, list the clauses or constraints needed
tpt-solver FILE --timeout 5 --fuel N  # wall-clock and step limits; expiry gives `unknown`
tpt-solver FILE --parallel N          # race N diverse CDCL workers (CNF only)
tpt-solver check PROBLEM PROOF        # check a proof file without solving
tpt-solver bench --seeds 5            # random 3-SAT ladder, CSV on stdout
tpt-solver completions bash           # shell completion script
tpt-solver man                        # man page
```

Run `tpt-solver --help` for every flag. Options such as `--model` and `-v`/`-q` control how much
is printed. The `check` subcommand verifies an existing proof against its problem without solving
it again.

## Output and exit codes

In the default (`human`) mode, the exit status is:

| Code | Meaning |
|------|---------|
| `0` | An accepted answer, or `unknown`. |
| `1` | The checker refused a SAT or UNSAT claim. This is a bug report. |
| `2` | A usage, I/O, or parse error. |

In `--output competition` mode the codes follow the SAT-competition convention: `10` for SAT,
`20` for UNSAT, and `0` for unknown.

Every printed verdict is one the checker returned. The proof formats are described in
[`docs/src/proof-format.md`](https://github.com/tpt-solutions/tpt-solver/blob/master/docs/src/proof-format.md).

## Library usage

```toml
[dependencies]
tpt-solver = "0.1"
```

Parse a DIMACS problem, solve it, and read the checker's verdict:

```rust
use tpt_solver::check::outcome::Outcome;
use tpt_solver::core::engine::SolveResult;
use tpt_solver::parsers::dimacs::parse_dimacs;
use tpt_solver::reference::solve_and_check_cdcl;

let input = "p cnf 3 4\n1 2 0\n-1 3 0\n-2 3 0\n-3 0";
let problem = parse_dimacs(input).expect("valid DIMACS");
let (claim, verdict) = solve_and_check_cdcl(&problem, 1_000_000);

assert_eq!(claim, SolveResult::Unsat);
assert_eq!(verdict, Outcome::Accept);
```

For whole files and strings, the `api` module does format detection, solving, and certification in
one call, and returns a `Report` with the claim, verdict, model, proof, and core:

```rust
use tpt_solver::prelude::*;

let options = Options { want_proof: true, ..Options::default() };
let report = solve_str("p cnf 1 2\n1 0\n-1 0\n", Format::Dimacs, &options)?;
assert_eq!(report.verdict, Outcome::Accept);
```

`use tpt_solver::prelude::*;` brings in the common names. The `tpt_solver::core` and
`tpt_solver::check` re-exports give direct access to the engine and kernel crates, so downstream
code needs to depend only on this crate.

For more examples, see [`examples/lib_usage.rs`](https://github.com/tpt-solutions/tpt-solver/blob/master/tpt-solver/examples/lib_usage.rs)
(run it with `cargo run -p tpt-solver --example lib_usage`) and the
[library chapter](https://github.com/tpt-solutions/tpt-solver/blob/master/docs/src/library.md) of the
user guide.

## Input formats and theories

| Format | Extensions | Theories | Notes |
|--------|------------|----------|-------|
| DIMACS CNF | `.cnf`, `.cnf.gz` | Propositional | Variable and clause-count caps reject oversized headers. Errors report line numbers. |
| SMT-LIB2 | `.smt2`, `.smt` | QF_LRA, QF_BV, QF_AX, QF_SAT (via Tseitin CNF) | `push` and `pop` scope the assertions. `define-fun`, `define-sort`, `declare-sort`, `reset`, and `get-value` are errors, not ignored. A single report refuses more than one `check-sat`; QF_BV scripts can use `reference::solve_bv_script`. |
| LP-MPS | `.mps` | QF_LRA feasibility | Free-format; the objective row is dropped. |

## Modules

| Module | Responsibility |
|--------|----------------|
| `parsers::dimacs` | DIMACS CNF parser, with line-numbered errors. |
| `parsers::smtlib2` | SMT-LIB2 tokenizer, S-expression parser, term AST, and lowerings to QF_LRA, QF_BV, QF_AX, and QF_SAT. The script keeps the assertions in force at each `check-sat`. |
| `parsers::mps` | Free-format LP-MPS parser (`ROWS`, `COLUMNS`, `RHS`, `RANGES`, `BOUNDS`, `ENDATA`). Lowers to the same `LraProblem` as the SMT-LIB2 LRA path. |
| `egraph` | Dependency-free e-graph preprocessing for the Boolean fragment (`and`, `or`, `not`, `xor`, `iff`, `ite`). Bounded like every other loop in the suite. |
| `api` | One-call entry points, `solve_str` and `solve_file`, plus `check_proof_text`. Returns a `Report`. |
| `policy` | Tiered, fail-closed fallback. `solve_certified` reseeds and rechecks a rejected SAT answer, then falls back to the reference DPLL, and finally returns `Unknown`. `solve_certified_portfolio` applies the same policy to the parallel path. |
| `portfolio` | Parallel portfolio SAT solving: diverse CDCL workers race the same CNF on OS threads behind a cooperative cancellation flag. |
| `reference` | Reference DPLL solver, and the `solve_and_check_*` entry points for CDCL, LRA, BV, and arrays. Each returns a `(claim, verdict)` pair. `solve_bv_script` answers each `check-sat` of an incremental QF_BV script and checks each one. |

## Cargo features

| Feature | Default | Meaning |
|---------|---------|---------|
| `std` | on | Standard-library support. |
| `serde` | off | Serialize reports (`Report`, `Stats`, `Proof`, `Model`, `Theory`) with `serde`. |

## Building and testing

```sh
cargo build -p tpt-solver
cargo test  -p tpt-solver

# tpt-benchmark run of the certified pipeline:
cargo bench -p tpt-solver --bench solve
```

The differential tests against Z3 run inside `cargo test -p tpt-solver`. They run only when `z3` is
on `PATH`, and otherwise do nothing, so offline runs stay green. The CI `differential-z3` job
installs Z3 and runs them.

The QF_BV differential covers widths 7 to 16 in the default run. The long sweeps are
`#[ignore]`d: run them with `cargo test --release -p tpt-solver --lib -- --ignored`. They
include the QF_BV differential at widths 17 to 128 and the QF_LRA differential over five
seeds, and the scheduled job in `.github/workflows/weekly.yml` runs them with Z3 installed.

## Documentation

- The [user guide](https://github.com/tpt-solutions/tpt-solver/tree/master/docs/src) covers the
  command line, input formats, proof formats, fuel and timeouts, the trust model, and library use.
  Build it locally with `mdbook build docs`.
- The [root README](https://github.com/tpt-solutions/tpt-solver/blob/master/README.md) describes the
  whole suite.

## Minimum supported Rust version

The MSRV is **Rust 1.85**, set in the workspace `Cargo.toml` and enforced by CI.

## Status and versioning

This crate is at version `0.1.0` and the API is not yet stable. Until 1.0, minor releases may make
breaking changes, and each one will be recorded in the [changelog](#changelog). The crate has not
yet been published to crates.io.

## Changelog

Changes are recorded in [CHANGELOG.md](https://github.com/tpt-solutions/tpt-solver/blob/master/tpt-solver/CHANGELOG.md),
which follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Workspace-wide changes are
also listed in the [root changelog](https://github.com/tpt-solutions/tpt-solver/blob/master/CHANGELOG.md).

## Contributing

Contributions are handled through GitHub issues. Please report a wrong answer, a crash, or a result
the checker refused, or suggest a new input format, theory, or CLI option. See
[CONTRIBUTING.md](https://github.com/tpt-solutions/tpt-solver/blob/master/CONTRIBUTING.md).

## License

Licensed under either of

* Apache License, Version 2.0 ([LICENSE-APACHE](https://github.com/tpt-solutions/tpt-solver/blob/master/tpt-solver/LICENSE-APACHE))
* MIT license ([LICENSE-MIT](https://github.com/tpt-solutions/tpt-solver/blob/master/tpt-solver/LICENSE-MIT))

at your option.
