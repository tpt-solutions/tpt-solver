# Changelog

All notable changes to the `tpt-solver` crate are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

The suite-wide changes are listed in the [root changelog](../CHANGELOG.md). This section covers
the parts that are specific to this crate.

### Added

- **Bit-vector front end.** SMT-LIB2 accepts `bvmul`, `bvudiv`, `bvurem`, and `bvslt`.
- **Z3 differential for QF_BV** at widths 7 to 16, run in CI, so bit-vector answers are
  compared with an independent solver.
- **QF_AX search in the reference solver.** The array path now uses the strengthened model search
  and the index case splits of the core engine.
- **Array differential ratchet.** The count of undecided array cases is recorded and may only go
  down.
- **`reference::solve_bv_script`** answers each `check-sat` of a QF_BV script with the formulas
  in force at that point. The kernel checks every answer.
- **Shifts by a variable amount** in SMT-LIB2: `bvshl` and `bvlshr` accept a non-constant amount.
- **Long Z3 differentials**, ignored by default and run by the scheduled job: QF_LRA over five
  seeds, and QF_BV at widths 17 to 128.
- **Rotates and extensions** in SMT-LIB2: `((_ rotate_left i) t)`, `rotate_right`, `zero_extend`
  and `sign_extend`.
- **Signed BV division** in SMT-LIB2: `bvsdiv`, `bvsrem` and `bvsmod`.
- **Parse error columns** for SMT-LIB2: the column of the failing command's opening parenthesis,
  counted in characters. DIMACS and MPS still report a line only.

### Changed (breaking)

- `Error::Parse` has a new `column` field, `0` when unknown. Code that destructures the variant
  without `..` must add it. `parsers::Located` gained the same field.
- Z3 queries in the differential tests have a 30 second limit. A timed-out query is skipped and
  counted, and the test fails if more than a tenth of its cases time out.

### Changed

- SMT-LIB2 `push` and `pop` scope the assertions instead of being errors. `check-sat-assuming`
  is accepted, and its assumptions are asserted for that check. `define-fun`, `define-sort`,
  `declare-sort`, `reset` and `get-value` are still errors.
- A script with more than one `check-sat` is an error in a single report, because the report
  carries one verdict. QF_BV scripts can use `reference::solve_bv_script` instead.

### Fixed

- **Unsound store walk** in the QF_AX path.
- **RUP checking of repeated and tautological literals.**
- **Acceptance of UNSAT formulas that contain an empty clause.**
- **Slow SMT-LIB2 lowering on small Boolean formulas.** Equality saturation bounded the nodes it
  created but not the matching work, so a ~700-byte script took about 15 seconds to lower to CNF
  in a debug build (found by the `smtlib2` fuzzer as a timeout). Matching now has a per-iteration
  budget; saturation stops early and the result is less simplified, never wrong.

## [0.1.0] — 2026-08-31

Initial public workspace release of the three-crate `tpt-solver` suite.

### Added

- **DIMACS parser** (`parsers::dimacs`): safe CNF parsing with propagated `SmtError`-style
  error handling.
- **SMT-LIB2 parser** (`parsers::smtlib2`): tokenizer, S-expression parser, term AST, and
  lowerings to QF_LRA, QF_BV, QF_AX, and QF_SAT (Tseitin CNF), wired into the CLI.
- **LP-MPS parser** (`parsers::mps`): free-format MPS lowering to the same `LraProblem` the
  SMT-LIB2 LRA path uses (feasibility engine, no objective optimization).
- **E-graph preprocessing** (`egraph`): dependency-free, bounded equality saturation over the
  Boolean fragment, verified by truth-table equivalence against exhaustive enumeration plus
  targeted rewrite unit tests.
- **Tiered fail-closed policy** (`policy`): `solve_certified` reseeds-and-rechecks on
  rejected SAT, falls back to the reference DPLL, then returns `Unknown`; plus an automatic
  rejection dump (`RejectionDump`) and a `VerdictTracker` for the accept/reject/inconclusive
  rate triad with a reject-threshold gate.
- **Parallel portfolio** (`portfolio` + `policy::solve_certified_portfolio`): diverse CDCL
  workers race the same CNF behind a cooperative-cancellation flag, with the same fail-closed
  fallback as the sequential path; covered by an oracle test trusting only `Accept`ed claims.
- **Reference solver and integration glue** (`reference`): `solve_and_check_*` entry points
  returning `(claim, verdict)` for CDCL, LRA, BV, and arrays, all certified end-to-end.
- **CLI** (`main`): file dispatch by extension (`.cnf` / `.smt2` / `.mps`), `--fuel`,
  `--parallel`, and `--bench` flags; re-export of `core` and `check`.
- Differential test harness vs. Z3 (`differential`) wired into CI, no-opping when `z3` is not
  on `PATH`.

[0.1.0]: https://github.com/tpt-solutions/tpt-solver/releases/tag/v0.1.0
