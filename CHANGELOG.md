# Changelog

All notable changes to tpt-solver are recorded here. The format is based on
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Added

- QF_LIA and a lazy DPLL(T) loop for QF_LRA and QF_LIA. Integer problems are decided
  over the non-negative split coordinates. Branch and bound is the fallback, and
  Gomory cuts are tried first. Every lemma and every model is checked by the kernel.
  Also `div` and `mod` by constants, with SMT-LIB Euclidean semantics. Design note:
  `docs/internal/dpllt.md`.
- Gomory cuts for QF_LIA. A cut comes from the tableau row of a fractional coordinate.
  It is a Chvátal–Gomory cut, certified by its multipliers, and the kernel re-derives
  it.
- Bit-vector simplification before bit-blasting: constant folding and sound identities,
  with a guard that the variables are consistent before blasting.

- QF_BV bit-vectors now support widths up to 128 bits (was 64). Values, the
  evaluator, the independent checker, and the SMT-LIB2 literals and `concat` /
  `extract` limits all moved to 128 bits.
- `api` module: `solve_str` and `solve_file` return a `Report` with the checker
  verdict, model, proof and core. The `prelude` module collects the common names.
- `check` subcommand, which verifies a proof file against its problem without
  solving.
- CLI output modes `--output human|json|competition`, using SAT-competition exit
  codes 10/20/0 in competition mode. Also `--timeout`, `--model`, `--stats`, `-v` and
  `-q`, plus `--format` and stdin (`-`).
- Gzip input, detected from its content.
- `bench` subcommand writing CSV, plus `completions` and `man` subcommands.
- `--emit-proof` works with `--parallel` and for QF_BV.
- `--explain` works for CNF, using a deletion core.
- Line numbers in DIMACS and MPS parse errors.
- Caps on DIMACS clause count and clause length, and on MPS and SMT-LIB2 variable
  counts.
- mdBook user guide in `docs/`.
- Incremental solving in `tpt-solver-core`: `sat::IncrementalSat` keeps its clauses and
  learnt clauses across calls, solves under assumptions, and reports the failed
  assumptions. `bv::IncrementalBv` adds `push`/`pop` scopes over QF_BV formulas.
- QF_BV shifts by a variable amount: `bvshl` and `bvlshr` accept an amount that is not a
  constant, as in SMT-LIB2.
- SMT-LIB2 `push` and `pop` take effect, and `check-sat-assuming` is accepted.
  `reference::solve_bv_script` answers every `check-sat` of a QF_BV script, and the kernel
  checks each answer.
- Core helpers in `bv_ops`: rotates, zero and sign extension, overflow predicates for add,
  subtract and multiply, and signed division, remainder and modulo.
- Long, ignored soundness tests: a Z3 differential for QF_LRA over five seeds and one for
  QF_BV at widths 17 to 128. A scheduled job in `.github/workflows/weekly.yml` runs them
  with Z3 installed.

### Changed

- `--bench` is now the `bench` subcommand.
- The CLI exit status for an answer the checker refused is `1`.
- Unsupported SMT-LIB2 commands (`define-fun`, `define-sort`, `declare-sort`, `reset` and
  `get-value`) are errors, where they used to be silently ignored. `push` and `pop` now
  scope the assertions. A single report refuses a script with more than one `check-sat`;
  use `reference::solve_bv_script` for QF_BV.
- Farkas certificate files print multipliers as `n` or `n/d`, where they used to
  print the `Debug` form.
- `todo.md` and `spec.txt` are at the repository root.
- The benchmark harness is `tpt-benchmark`, pinned by git revision, in place of criterion,
  which needed a Rust newer than the 1.85 MSRV.
- Kani proof harnesses run in the scheduled job rather than on every CI run.

### Fixed

- `Int` symbols were treated as reals, so an integer problem such as `0 < x < 1` could
  get a rational answer. `Script::to_lra` now rejects them, and the integer path gives
  the answer.
- Fourier–Motzkin elimination ran out of fuel on small systems, because it kept rows
  that a tighter row with the same coefficients dominated. It now prunes them. Strict
  systems that Simplex cannot classify are decided by Fourier–Motzkin too.

- The QF_BV proof note is only printed for UNSAT answers.
- The `changelog` manifest key, which Cargo rejected, is removed.
- The egraph rule table reports malformed rules as errors instead of panicking.
- Fourier–Motzkin elimination charges fuel for row copies and pair scans, so the budget
  bounds the work done in each step.

## Earlier history

Phases 0 through 6 of the project plan are recorded in `todo.md`. They
cover the certified CDCL engine, Simplex and Farkas certificates, bit-vector and
array theories, the parsers, the parallel portfolio, and the initial CLI. Phases 7 to 9 are in progress
and are tracked in the same file.
