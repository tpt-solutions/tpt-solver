# tpt-solver — Project Todo

A high-performance constraint, SAT, and SMT solver suite in pure Rust, built on
a certificate architecture: an untrusted, aggressively-optimized search engine
paired with a small, independently-verified checker kernel that revalidates
every answer.

Dual licensed under MIT or Apache-2.0, at your option — Copyright (c) 2026 TPT
Solutions.

---

## Phase 0 — Project Setup

- [x] `git init` + Rust `.gitignore`
- [x] Cargo workspace root `Cargo.toml` with three members: `tpt-solver-core`,
      `tpt-solver-check`, `tpt-solver` (periphery)
- [x] Scaffold `tpt-solver-core` crate (`no_std` + `alloc`, zero deps)
- [x] Scaffold `tpt-solver-check` crate (`no_std` + `alloc`, zero deps)
- [x] Scaffold `tpt-solver` periphery crate (binary/lib)
- [x] Add `LICENSE-MIT` and `LICENSE-APACHE` at repo root (TPT Solutions, 2026)
- [x] Set `license = "MIT OR Apache-2.0"` in each crate's `Cargo.toml`
- [x] `README.md` with project summary + license section
- [x] `#![deny(clippy::unwrap_used, clippy::panic)]` lint gate on
      `tpt-solver-core`
- [x] CI workflow skeleton (filled in during Phase 1)

## Phase 1 — Foundation (Months 1–2)

- [x] `tpt-solver-core` exact-math types: a custom `i128`-backed [`Rational`]
      (`tpt-solver-core/src/rational.rs`). The spec permits a custom exact-rational
      *provided* it is differentially fuzzed against a reference oracle from day one;
      the `cargo-fuzz` harnesses (DIMACS + SMT-LIB2 parsers) are in place, and
      `rational.rs`'s `oracle` proptest module now differentially checks
      add/mul/neg/cmp/checked_div/is_zero/is_negative against `num-rational`'s
      arbitrary-precision `Ratio` (a dev-dependency-only oracle, never a runtime
      dependency of this `no_std` crate).
- [x] Unified IR: newtypes (`VarId(NonZeroU32)`, `ClauseId(NonZeroU32)`)
- [x] Generation/session-tagged phantom types for IDs (prevents stale-ID reuse
      across incremental push/pop)
- [x] Typestate for solver lifecycle (`Solver<Solving>` vs. `Solver<Model>`)
- [x] Arena + trail-stack memory for O(1) backtracking
- [x] Fuel system on every loop (return `Unknown` on depletion, never loop/panic)
- [x] Stand up `tpt-solver-check` as its own crate from day one
- [x] Core checker kernel implemented from day one: three-way `Outcome`
      (Accept/Reject/Inconclusive), SAT model recheck, and a correct unit-
      propagation RUP/LRAT checker (certificate emission from the CDCL engine
      lands in Phase 2, but the kernel validates by re-deriving RUP).
- [x] Differential test harness vs. Z3 wired into CI immediately
      (`differential-z3` job in `.github/workflows/ci.yml` installs `z3` via apt
      and runs `differential_vs_z3_when_available`, which shells out to `z3` on
      `PATH` and no-ops elsewhere so local/offline runs stay green).
- [x] Reject/inconclusive/accept rate tracking + explicit threshold gate wired
      into the same CI harness from day one
      (`VerdictTracker` + `differential_corpus_agrees_and_is_accepted` gate the
      reject rate at 0.0 on every `cargo test`, which runs in the `build-and-test`
      CI job). Found and fixed two real soundness bugs while getting this gate to
      actually pass: `tpt-solver-core/src/sat.rs` didn't dedupe/detect-tautology
      on clause literals, so a duplicated literal corrupted the two-watched-literal
      invariant; `tpt-solver-core/src/lra.rs`'s two-phase Simplex let artificial
      columns (Phase-1 cost 1) re-enter the basis as if their cost were 0. Also
      fixed pre-existing `cargo fmt`/`cargo clippy -D warnings` failures across the
      workspace so the CI gates this item depends on can actually go green.

## Phase 2 — SAT engine + first certificates (Months 3–4)

- [x] CDCL SAT engine: two-watched literals, VSIDS, restarts, clause deletion
      (`tpt-solver-core/src/sat.rs`)
- [x] LRAT proof emission from the CDCL engine (learned-clause chain ending in the
      empty clause; validated by the kernel's unit-propagation RUP checker)
- [x] LRAT checker in `tpt-solver-check` (RUP core; full hint-validated LRAT TBD)
- [x] Three-way checker outcome type: Accept / Reject / Inconclusive
- [x] Kani harnesses on fuel, literal-packing, and trail/arena backtracking code
      (`tpt-solver-core/src/kani_harnesses.rs`, `#[kani::proof]`, run via
      `cargo kani -p tpt-solver-core`; a `kani` job runs weekly in `.github/workflows/weekly.yml`)
- [x] `tpt-telos`-targeted invariants implemented as `proptest` property tests
      (`tpt-solver-core/src/invariants.rs`): fuel accounting, arena/trail offset
      math, literal packing — the bounded linear-arithmetic properties §5.2 lists.
      NOTE: `tpt-telos` (github.com/tpt-solutions/tpt-telos) is a *separate*
      verification-language compiler with its own Fourier–Motzkin SMT core; it is
      not an embeddable Rust dependency, so its contracts are realized here as
      runnable property/Kani proofs rather than `.telos` spec files.

## Phase 3 — LRA theory + certificates (Months 5–6)

- [x] Simplex + Fourier-Motzkin for QF_LRA in the core
      (`tpt-solver-core/src/lra.rs`: `fourier_motzkin` for UNSAT/Farkas, plus a
      two-phase Simplex `lra_model` that extracts a SAT model; the kernel
      re-checks the model via `check_lra_model`, so LRA SAT answers are now
      `Accept` rather than `Inconclusive`).
- [x] Farkas certificate emission from the FM prover
- [x] Farkas certificate checking in `tpt-solver-check`
- [x] `tpt-telos` contracts on fuel accounting and Simplex pivot bounds
      (blocked: `tpt-telos` is a separate external tool; realized here as
      `proptest`/`invariants.rs` property tests instead — see Phase 2 note.
      `lra_model_terminates_and_is_self_consistent` in
      `tpt-solver-core/src/invariants.rs` covers the Simplex side and caught the
      artificial-variable re-entry bug fixed in Phase 1 above).

## Phase 4 — Periphery & integration (Months 7–8)

- [x] SMT-LIB2 parser (`tpt-solver/src/parsers/smtlib2.rs`): tokenizer, S-expr
      parser, term AST, and two lowerings — QF_LRA (linear constraints) and QF_SAT
      (Tseitin CNF). Wired into the CLI; routes `.smt2` files to LRA or SAT.
- [x] DIMACS parser (`tpt-solver/src/parsers/dimacs.rs`) with safe error handling
- [x] LP-MPS parser (`tpt-solver/src/parsers/mps.rs`): free-format MPS (`ROWS`,
      `COLUMNS`, `RHS`, `RANGES`, `BOUNDS`, `ENDATA`); lowers to the same
      `LraProblem` the SMT-LIB2 LRA path uses, so it's solved via the existing
      FM/Simplex engine and re-checked by the kernel. `N` rows (incl. the
      objective) are parsed but dropped — this is a feasibility engine, not an LP
      optimizer. Wired into the CLI (`tpt-solver FILE.mps`) and given a
      `cargo-fuzz` target (`fuzz/fuzz_targets/mps.rs`).
- [x] `cargo-fuzz` target scaffold for the DIMACS parser (`fuzz/`, detached
      workspace; run with `cargo +nightly fuzz run dimacs`) plus a `smtlib2` fuzz
      target exercising `parse_script` → `to_lra`/`to_cnf`.
- [x] `egg`-based e-graph preprocessing (`tpt-solver/src/egraph.rs`): equality
      saturation over the Boolean fragment (`and`/`or`/`not`/`xor`/`iff`/`ite`)
      that `Script::to_cnf` Tseitin-encodes, wired in as a pass before encoding.
      Bounded like every other loop in the suite (node/iteration limits, no
      unbounded saturation). Verified with a direct semantic check, not just a
      re-solve comparison: a `proptest` generates random small formulas and
      checks the original and simplified terms agree on *every* assignment of
      their variables (truth-table equivalence), plus targeted unit tests for
      individual rewrites (double-negation, annihilators, etc).
- [x] CLI and I/O: `tpt-solver` binary parses a `.cnf`, solves with CDCL, and
      prints the checker-validated verdict (`--fuel N` supported). Argument parsing
      uses `clap` (derive), adopted in Phase 6.
- [x] Tiered live-request fallback policy (`tpt-solver/src/policy.rs`): fail-closed,
      reseed-and-recheck on rejected SAT, fall back to the simpler reference DPLL,
      `Unknown` as the true last resort. `solve_certified` implements the pipeline.
- [x] Automatic rejection dump (input, certificate, engine path, fallback tier
      reached) via `RejectionDump`; plus a `VerdictTracker` for the §6.3
      accept/reject/inconclusive rate triad and a reject-threshold gate.

## Phase 5 — Advanced theories & hardening (Months 9–11)

- [x] BitVector theory in core + matching checker in `tpt-solver-check`
      (`tpt-solver-core/src/bv.rs` + `tpt-solver-check/src/bv.rs`). Fragment:
      fixed-width (≤128-bit) word-level terms over var/const/not/neg/and/or/
      xor/add/sub, constant shifts, concat and extract; assertions are unsigned
      equality and `<`. Decision procedure is eager **bit-blasting onto the
      existing certified CDCL** (`sat::solve_cnf`) — SAT answers are decoded to
      word models and re-certified by the kernel's *independently written*
      evaluator (`check_bv_model`; short models are `Inconclusive`, never
      zero-padded); UNSAT ships the blast plus the CDCL LRAT proof, revalidated
      by `check_bv_unsat` via the existing RUP checker. Documented residual
      trust surface: the encoder circuits are not re-derived by the kernel;
      that gap is closed by differential brute-force property tests (`oracle`
      module: engine verdict must agree with exhaustive enumeration on random
      small-width problems, both directions).
- [x] Array theory in core + matching checker in `tpt-solver-check`
      (`tpt-solver-core/src/array.rs` + `tpt-solver-check/src/array.rs`).
      Fragment: QF_AX ground **positive equalities** over element terms
      (var/const/select) and array terms (avar/constarray/store) — no
      disequalities yet, so every UNSAT manifests as two distinct constants
      proven equal, exactly what the certificate captures. Engine: congruence
      closure modulo the select-over-store axioms (same-index, walkthrough,
      constant-array, congruence), fuel-bounded; walkthrough assumptions that
      get invalidated by later index merges trigger a ban-and-retry so shipped
      facts always satisfy their preconditions. Certificates list axiom
      instances whose *local* term shape the kernel checks syntactically and
      whose preconditions it decides with its own union-find at replay time
      (`check_ax_unsat`, stratified application); constants can only enter a
      class through input assertions or store/constarray operands embedded in
      the checked shape, so fabricated facts cannot manufacture a clash. The
      engine additionally replays every certificate with its own naive mirror
      of the kernel algorithm before claiming `Unsat`, and self-evaluates every
      model before claiming `Sat` (both degrade to `Unknown`/`Inconclusive`
      rather than guessing). Models are concrete arrays (default + sorted
      finite entries), re-checked by `check_array_model`. Wired end-to-end via
      `solve_and_check_bv` / `solve_and_check_arrays` in
      `tpt-solver/src/reference.rs` with certified SAT+UNSAT round-trip tests.
- [x] Continued differential/property testing at scale (ongoing; this pass added
      `differential_lra_vs_z3_when_available` in `tpt-solver/src/differential.rs`
      — the Z3 differential lane previously only covered QF_SAT, not QF_LRA — plus
      the Simplex pivot-bounds property test noted in Phase 3 and the e-graph
      truth-table property test noted in Phase 4. Real bugs found this pass:
      see the Phase 1 CDCL/Simplex notes and the audit finding below).
      This phase's additions found **three real CDCL soundness bugs** in
      `tpt-solver-core/src/sat.rs` (all exposed by the BV certification tests,
      all fix verified by the full suite): (1) `cancel_until` shrank the trail
      below the propagation head, letting `propagate` become a no-op after any
      backjump so pure decisions could produce clause-violating "Sat" models —
      head now clamped; (2) `reduce_db` rebuilt watchers blindly on
      `lits[0..2]`, which can watch two already-false literals so a surviving
      clause is never visited again — rebuild now watches non-false literals
      and reports level-0 falsification; (3) `analyze` collected current-level
      literals into the learnt clause (non-MiniSat semantics), producing
      non-asserting clauses whose swallowed enqueue failures let search wander
      past real contradictions — rewritten as proper first-UIP analysis, and
      `add_learnt` now surfaces falsified learnts as UNSAT instead of ignoring
      the failed enqueue.
      This pass's oracle tests (`solve_cnf_agrees_with_brute_force`,
      `blast_bv_agrees_with_semantics`) caught **two further `analyze()` bugs**
      in that same first-UIP rewrite: (4) satisfied literals were being marked
      `seen` during clause-literal scanning, corrupting the path-count and
      sending the trail scan into an unrecoverable empty-learnt bail that
      burned all fuel to `Unknown` — fixed by only marking a literal `seen`
      when it is actually falsified (`self.value(q) == Some(false)`); (5) the
      resolution step assumed, MiniSat-style, that a reason clause always has
      its propagated literal at index 0, but this engine's `propagate` has no
      such invariant (a watch swap can leave the propagated literal at index 1
      instead), so skipping index 0 on non-initial steps silently dropped a
      real antecedent literal — this produced a *wrong-polarity* unit learnt
      clause (e.g. asserting a gate output must be `true` when it is
      structurally forced `false`), a genuine soundness bug, not just an
      Unknown. Fixed by scanning every literal unconditionally; the earlier
      `value(q) == Some(false)` guard already excludes the pivot correctly, so
      the index-based skip was both unneeded and unsafe. Regression tests
      `bv::tests::bv_self_xor_equation_is_sat` and
      `sat::tests::solve_cnf_agrees_with_brute_force` cover these.
- [ ] SAT-COMP/SMT-COMP benchmark runs (performance, not correctness) — still
      open: requires competition hardware, benchmark corpora, and run windows;
      nothing to execute offline.
- [x] Full line-by-line audit of `tpt-solver-check` — found and fixed a **critical
      soundness bug** in `lrat.rs`'s `check_rup`: unit propagation recorded only
      the *variable* of a pending unit literal and always assigned it `True`,
      ignoring polarity. For a negative unit literal (e.g. a lone clause `(¬x)`,
      itself satisfiable by `x = false`) this drove the checker to a false
      self-conflict, so `check_proof` could `Accept` a bogus UNSAT proof for a
      satisfiable formula — the trusted kernel accepting a wrong answer, the one
      thing the whole certificate architecture exists to prevent. Fixed by
      tracking the desired post-propagation state alongside the variable index.
      Also hardened `lra.rs`'s `check_lra_model` to return `Inconclusive` on a
      too-short model instead of silently zero-padding missing coordinates.
      `sat.rs`/`outcome.rs` reviewed with no issues found. Regression tests added
      for both. This audit predates the Phase 8 QF_AX store-walk fix, so it does
      not cover that rule (see Phase 9b).
- [x] Parallel portfolio SAT solving, with the shared-state concurrency it
      introduces wired through `loom` before merging, as this item long
      required. Several diverse CDCL workers (`tpt_solver_core::sat::
      solve_cnf_worker`, each seeded to branch differently — otherwise every
      worker would be fully deterministic and finish in lockstep) race the
      same CNF on OS threads (`tpt-solver/src/portfolio.rs`); the one shared
      mutable state is a cooperative-cancellation flag
      (`tpt_solver_core::cancel::Cancel`, an `Arc<AtomicBool>`) that every
      worker polls once per search step, so the losers stop promptly once a
      winner's answer is checker-`Accept`ed instead of running to their own
      fuel exhaustion. Kept deliberately small in blast radius: `Cancel` is
      checked from exactly one place (`CdclSolver::search`'s existing
      per-step loop), so `Fuel` and every other theory (LRA/BV/array) are
      untouched, and `solve_cnf`'s signature/behavior is unchanged (it is now
      a thin wrapper over `solve_cnf_worker` with `seed=0, Cancel::none()`).
      `tpt-solver-core/tests/loom_cancel.rs` model-checks the flag itself
      under every thread interleaving `loom` can enumerate (a `loom`
      CI job, mirroring the `kani` job); everything past that flag —
      spawning threads, collecting results over `std::sync::mpsc` — is
      ordinary message passing, no further shared mutable state to verify.
      `policy::solve_certified_portfolio` gives the portfolio path the exact
      same fail-closed tiered fallback (reference DPLL, then `Unknown`+dump)
      as the sequential `solve_certified`; wired into the CLI via
      `tpt-solver FILE.cnf --parallel N`. Covered by a differential-style
      oracle test (`portfolio::tests::portfolio_agrees_with_brute_force`,
      same idiom as `sat::tests::solve_cnf_agrees_with_brute_force`) trusting
      only `Accept`ed portfolio claims against exhaustive enumeration.

## Phase 6 — Security audit follow-ups, CI hardening, adoption tooling (2026-08-31)

Triggered by a full project review (stub/TODO sweep, security audit, tooling/adoption
audit). The stub/TODO sweep found nothing to fix (Phases 0–5 above are complete
modulo the infra-blocked benchmark item); this phase tracks what the security and
tooling audits did find. All items below are done.

- [x] Fixed panic-on-overflow in `sub_vec` (`tpt-solver/src/parsers/smtlib2.rs`):
      replaced `.expect("sub_vec: overflow")` with the same `SmtError::BadNumber`
      propagation already used by every other overflow site in the file. Was
      reachable from untrusted `.smt2` input via `mk_cmp`'s LRA constraint
      lowering. Regression test: `sub_vec_overflow_is_a_bad_number_error_not_a_panic`.
- [x] Capped SMT-LIB2 s-expression nesting depth in `parse_sexps`
      (`tpt-solver/src/parsers/smtlib2.rs`, `MAX_SEXP_DEPTH = 512`) with a new
      `SmtError::TooDeep` variant, closing an unbounded-recursion stack-overflow
      DoS on crafted deeply-nested `.smt2` input. A single depth check in this one
      choke point transitively bounds every downstream recursive walk
      (`sexp_to_term`, `linear`, `collect_constraints`, `Encoder::encode`,
      `bv_term`, `ax_side`); DIMACS/MPS parsers are unaffected (line/token-based).
      Regression test: `deeply_nested_sexp_errors_instead_of_overflowing_the_stack`;
      corpus seed added at `fuzz/corpus/smtlib2/deep_nesting`.
- [x] Added `deny.toml` + an advisory (non-blocking, `continue-on-error`)
      `cargo-deny` CI job for RUSTSEC advisories/license policy.
- [x] Added a `fuzz-smoke-test` CI job running the existing `dimacs`/`mps`/
      `smtlib2` fuzz targets for 60s each on a nightly toolchain.
- [x] Added an `msrv` CI job pinning `rust-toolchain@1.85` (matches the declared
      `rust-version` in the workspace `Cargo.toml`, previously unverified).
- [x] Adopted `clap` (derive) for the CLI (`tpt-solver/src/main.rs`), replacing the
      hand-rolled arg loop; gets `--help`/`--version` plus the two new flags below.
      Only touches the periphery crate; `tpt-solver-core`/`tpt-solver-check` stay
      dependency-free.
- [x] Expanded `README.md` with "Installing" and "CLI usage" sections and refreshed
      the stale "Status" section (previously said only Phase 0–1 were done).
- [x] Added `tpt-solver/examples/lib_usage.rs` demonstrating `tpt-solver-core`/
      `tpt-solver` used as a library (in-memory SAT + LRA problems), runnable via
      `cargo run --example lib_usage`.
- [x] Added `rust-toolchain.toml` pinning 1.85 (the MSRV) for local dev builds.
- [x] Added `.github/workflows/release.yml`: tag-triggered (`v*`) build of
      `tpt-solver` binaries for linux/macOS/windows, attached to a GitHub Release.
- [x] `--emit-proof FILE`: added `check_cdcl_answer_with_proof` /
      `solve_and_check_cdcl_with_proof` / `solve_and_check_lra_with_cert` in
      `tpt-solver/src/reference.rs`, exposing the `LratProof`/`FarkasCertificate`
      that were already being built and discarded. The CLI dumps a DRAT-style
      clause list for CNF/DIMACS UNSAT, or `(index multiplier)` pairs for LRA
      UNSAT (SMT-LIB2/MPS). Not yet wired for QF_BV/QF_AX or `--parallel`.
- [x] `--explain`: LRA-only UNSAT core (SMT-LIB2/MPS) — projects the Farkas
      certificate's nonzero-multiplier constraints back onto the original
      constraint list; no new algorithm needed. A CNF/SAT UNSAT core needs real
      engine-level clause-provenance tracking (RUP hints aren't populated yet) and
      remains out of scope.

Also found in passing: `cargo clippy --workspace --all-targets -- -D warnings`
(the exact command the `build-and-test` CI job runs) failed on several array and
egraph/MPS lints. Those are fixed; the command is clean as of Phase 7.

## Phase 7 — Gap fixes, CLI/library ergonomics, packaging, adoption tooling (2026-11-04)

Plan: `C:\Users\Phillip\.claude\plans\review-project-fix-any-vivid-quokka.md`.

### 7a — Fixes
- [x] Heap unit/proptest in `sat.rs` (decide order matches old argmax); commit the
      VSIDS-heap diff.
- [x] DIMACS fuzz seed with a huge-variable header (`fuzz/corpus/dimacs`); commit the
      `MAX_VARIABLES` / `TooManyVariables` diff. (The `fuzz/corpus` directory is
      git-ignored, so the seed was force-added.)
- [x] `main.rs`: QF_BV "--emit-proof/--explain not supported" note printed for any
      non-Sat result; now only for Unsat.
- [x] Removed invalid `changelog` manifest key (core, check, tpt-solver, fuzz).
- [x] SMT-LIB2: return `Unsupported` for `push`/`pop`/`reset`/`define-fun`/
      `define-sort`/`declare-sort`/`check-sat-assuming`/`get-value` (previously silent
      no-ops that can give wrong answers); error on malformed `declare-*` and
      `(assert)` with no body.
- [x] Replace `panic!` in `egraph.rs` (unknown rewrite operator) with a typed error;
      the built-in rule table is now fallible (`rules() -> Result`). `reference.rs`'s
      `.expect` on a zero literal is kept as a documented `Problem` invariant (the
      parsers never produce one; fields are public, so hand-built problems can still
      trip it).
- [x] Size caps: DIMACS clause count (`MAX_CLAUSES`) and clause length
      (`MAX_CLAUSE_LEN`); MPS columns and SMT-LIB2 declared symbols capped at the
      same `MAX_VARIABLES`. Not capped: SMT-LIB2 Tseitin auxiliary variables, which
      grow with formula size and need a term-size limit instead.
- [x] Stale text: `engine.rs` "not implemented" comment; both READMEs (broken
      `tpt_solver::engine::SolveResult` snippet, "clap CLI planned", missing
      `--emit-proof/--explain`, "no release binaries", duplicated test command);
      `todo.md` placeholder/arg-parser/clippy-failing notes (Phases 0, 4, 6).

### 7b — Acknowledged feature gaps
- [x] `--emit-proof` with `--parallel`: the portfolio returns the winning worker's
      checked proof (`portfolio::solve_and_check_cdcl_portfolio_with_proof`).
- [x] `--emit-proof` for QF_BV: the proof passed to `check_bv_unsat` is exported
      (DRAT-style, over the bit-blast; see `docs/src/proof-format.md`).
- [x] CNF `--explain`: done with a deletion-based core (one certified solve per clause)
      rather than clause-provenance hints. The core is irreducible but not guaranteed
      minimal. Recording antecedents in `sat.rs::analyze` is still open for a cheaper
      core and for LRAT hints.
- [x] Array disequalities / extensionality (core + check). Done: an UNSAT names the
      asserted disequality whose sides merged, which the kernel checks against the
      input. SAT models give each array class a default and each element class a
      fresh value, and the self-check decides whether a disequality holds. Incomplete by
      design: cases the closure and the model cannot settle return `unknown`.
- [x] Document in `--help` that MPS is feasibility-only (objective dropped).

### 7c — CLI and library ergonomics
- [x] Single `run() -> Result<ExitCode, CliError>`; `process::exit` is gone from the
      solve path (the CLI maps errors to exit code 2 in `main`).
- [x] Content-based format detection, `--format`, stdin (`-`), `.gz` input.
- [x] `--output {human,json,competition}` with competition `s`/`v` lines and exit
      codes 10/20/0; `--model`, `--timeout`, `-v/-q`, `--stats`.
- [~] Parse errors carry a line number for DIMACS, MPS and SMT-LIB2 (the line of the
      failing command; structural errors report line 0). SMT-LIB2 errors also carry a
      character column, the opening parenthesis of the failing command (`87b4283`). DIMACS
      and MPS columns are still open: their errors do not track token positions yet.
- [x] Subcommands: `check <problem> <proof>`, `bench` (CSV), `completions <shell>`,
      `man` (clap_mangen).
- [x] Library: `prelude`, `solve_str`/`solve_file` returning `Result<Report, Error>`
      with a unified `Error`; `#![warn(missing_docs)]`; examples.
- [x] Optional `serde` feature for the library: `Report`, `Stats`, `Proof`, `Model` and `Theory` serialize, with the same field names as `--output json`.
- [~] Proof format documented exactly in `docs/src/proof-format.md`. The `drat-trim`
      cross-check is still open. The source was reachable, but compiling it was denied
      by the permission classifier in this session, so it has not been run.

### 7d — Packaging and CI
- [x] `version = "0.1.0"` on path deps; homepage, documentation and include lists; each
      crate ships its licence files. `cargo publish --dry-run` runs in CI for core.
      The dependent crates can only be dry-run after core is published.
- [x] cargo-dist release (six targets, shell and PowerShell installers, sha256
      checksums) generated into `.github/workflows/release.yml`; README badges.
- [x] GHCR `Dockerfile` (multi-stage, Rust 1.85 build). Built locally with Docker Desktop
      and run on a CNF and an SMT-LIB QF_BV file (both answered and kernel-verified). No
      publish workflow was added; that still needs a decision on registry and tags.
- [x] CI: Linux/Windows/macOS test matrix, blocking `cargo-deny`, `cargo doc -D
      warnings`, `no_std` build of core/check for `wasm32-unknown-unknown`, rust-cache,
      Dependabot.
- [~] Kani harnesses on `tpt-solver-check` written (model acceptance, refutation of a
      satisfiable formula, zero Farkas multiplier), and the CI Kani job runs them. Kani
      supports only Linux and macOS, so they have not been run here. The same claims
      are checked exhaustively by `tests/kernel_guarantees.rs` on every platform.
- [x] `CONTRIBUTING.md`, `SECURITY.md`, root `CHANGELOG.md`, issue and PR templates;
      `spec.txt` and `todo.md` moved to `docs/internal/`.

### 7e — Adoption tooling
- [x] WASM playground: `tpt-solver-wasm` crate, page in `tpt-solver-wasm/web/`, and
      Pages deploy of the book plus the playground. The WASM module was tested under
      Node.
- [x] Python bindings: `tpt-solver-py` (PyO3 0.23 / maturin) with `solve`, `solve_cnf`
      and `check`. 10 pytest tests pass locally. A tagged PyPI publish job is in
      `python.yml`. It needs PyPI trusted publishing configured.
- [~] Benchmark harness: tpt-benchmark benches (`tpt-solver/benches/solve.rs`, pinned
      to git rev `4299fec`), `bench/` corpus runner, scheduled job and llvm-cov job.
      Migrated from criterion, which needed rustc 1.86 and broke the 1.85 MSRV.
      `run.py --oracle CMD` compares against any SAT-competition solver,
      and was tested with a stub oracle that agreed on all 12 instances. No real
      minisat was run, because none is installed here.
      Local solve numbers (two runs, not on a quiet machine): 100-variable CDCL
      about 720–735 µs/iter (±1%); 200-variable CDCL about 15.4–15.8 s/iter with no
      error estimate; API DIMACS-200 at 162 ms (±1%) and 345 ms (±46%). tpt-benchmark
      flagged the environment as noisy both times.
- [ ] Benchmark numbers on a quiet machine, including the 200-variable case, which
      needs fewer samples or a smaller instance to get an error estimate.
- [x] Docs site (mdBook): trust model, formats, proof formats, fuel versus timeout,
      library use and FAQ; deployed by the Pages workflow.
- [ ] Still open from Phase 6: SAT-COMP / SMT-COMP benchmark run (needs the official
      corpora and hardware).

## Phase 8 — BV division and signed comparison (for tpt-invariant) — uncommitted

- [x] **Soundness fix, QF_AX store walk**: the engine and the checker walked through a
  `store` whenever the two indices were merely not yet equal, so
  `select(store(a, i, 1), j) != select(a, j)` was reported UNSAT and the checker
  accepted it. The walk now needs entailed distinctness (an asserted disequality
  between the index classes, or different constants). Regression tests in core and
  check. The Z3 differential case 5 now returns `unknown` instead of a wrong `unsat`.
  Engine and checker both still lack extensionality, so such cases stay undecided.

- [x] `BvBinOp::Udiv` / `BvBinOp::Urem`: unsigned division and remainder with SMT-LIB's zero-divisor convention. Restoring-division circuit in the blaster, a width+1 partial remainder, and eval in core and checker (`BvTerm::udiv`, `BvTerm::urem`)
- [x] `BvAssertion::Slt`: signed less-than, as a flipped-sign-bit `ult` (`BvAssertion::slt`); eval in core and checker; parsed from `bvslt`
- [x] SMT-LIB2 names `bvudiv`, `bvurem`, `bvslt` accepted by the parser, the e-graph classifier, and the Z3 serializer (`differential.rs`)
- [x] `tpt-solver-core/tests/bv_division.rs`: every constant pair at widths 1–4 against SMT-LIB, plus a variable-dividend model check
- [x] Variable shifts (`bvshl`/`bvlshr` with a non-constant amount, barrel shifter in `bv.rs`), rotates, zero/sign extension, and unsigned/signed add/sub/mul overflow predicates in `tpt-solver-core/src/bv_ops.rs`
- [x] Signed division in the core: `bv_ops::sdiv`, `srem`, `smod` (SMT-LIB `bvsdiv`/`bvsrem`/`bvsmod`), built from `udiv`/`urem` on absolute values. Checked on every constant pair at widths 1–4 (`tpt-solver-core/tests/bv_signed_div.rs`), and end-to-end through the SMT-LIB parser (`tpt-solver/tests/bv_signed_script.rs`, including the zero-divisor cases)
- [x] Rotates and extensions are wired into the SMT-LIB parser as `((_ rotate_left i) t)`, `((_ rotate_right i) t)`, `((_ zero_extend i) t)` and `((_ sign_extend i) t)` (`tpt-solver/tests/bv_indexed_script.rs`). Rotation amounts are taken modulo the width, as SMT-LIB defines them.
- [~] The overflow predicates are still core-only. They have no standard SMT-LIB name (the names that exist are solver extensions), so no parser syntax was chosen for them.
- [x] Commit: `022ddec` (Phase 8 and the BV/incremental work) and `3a60c11` (signed division), both on master, not pushed.
- [ ] Bump the git pin in tpt-invariant's `tpt-invariant-core/Cargo.toml` to a revision that is on GitHub. Blocked: `022ddec` and `3a60c11` exist only locally, and a pin to them would not build for anyone else. Needs a push first.
- Known: `differential::differential_array_vs_z3_when_available` fails on a clean HEAD too (QF_ALIA case 5 disagrees with Z3). Not caused by this phase

## Phase 9 — Soundness hardening and array decidability (2026-11-30)

Triggered by the QF_AX store-walk soundness bug (fixed in Phase 8, see above), which
the Z3 differential caught and the existing checks did not.

### 9a — Verification of the fix and of the test oracles
- [x] Regression tests fail on the pre-fix engine and checker: the forged walk
      certificate is rejected by the old checker, and the two core tests fail on
      the old engine (checked by swapping in HEAD sources and reverting).
- [x] `ax_unsat_claims_have_no_small_witness` (`tpt-solver/src/differential.rs`):
      brute-force oracle over a small universe, independent of Z3. It refutes any
      UNSAT claim that a witness contradicts. It catches the old bug on case 8 with
      the pre-fix engine.
- [x] Ran `ax_unsat_witness_long` (ignored, 20 000 cases) in release mode: passed,
      391 s. Wired into a `soundness-sweeps` job in `.github/workflows/weekly.yml`
      (the file is the weekly schedule), with z3 installed.
- [x] Brute-force witness oracle for QF_BV: `bv_unsat_claims_have_no_small_witness`
      (widths 1–4, up to three variables) and the ignored 20 000-case
      `bv_unsat_witness_long`. Both also require every decided verdict to be
      kernel-accepted. The oracle caught a real bug (below). A deliberately broken
      `ult_lit` in the blaster was caught by the kernel-acceptance check, not by the
      witness check.
- [x] Checker bug found by the BV oracle: `check_rup` (`tpt-solver-check/src/lrat.rs`)
      treated a repeated literal in a clause as two open literals, and a tautology as
      a unit, so it refused a valid learned unit on an UNSAT BV problem. The blaster
      emits such clauses. Fixed, with two unit tests and the permanent regression
      `bv_unsat_proof_with_repeated_literals_is_accepted`. The bug only made the
      checker too strict (no wrong acceptance), but a false Reject looks like an
      engine bug, so it mattered.
- [x] The CNF path also reported `checker: inconclusive` on the same CNF before the
      fix. Rerunning the CLI on that CNF after the fix gives `checker: accept`, which
      confirms it was this bug.
- [x] Brute-force oracle for QF_LRA is not meaningful on rationals. Rely on Farkas
      checking plus the model check, and add a Z3 differential with more seeds.
      Done: `differential_lra_vs_z3_long` (ignored; 5 seeds x 1000 cases) runs in the
      scheduled `soundness-sweeps` job.

### 9b — Re-audit of the checker rules
- [x] `tpt-solver-check/src/lra.rs` `check_farkas`: sign of multipliers, coefficient
      cancellation, and strict/non-strict contradiction logic reviewed. No issue.
- [x] `tpt-solver-check/src/bv.rs`: `holds`/`formula_holds` semantics reviewed,
      including `bvudiv`/`bvurem` at zero divisor and signed `Slt` at width 128.
      No issue.
- [x] `tpt-solver-check/src/array.rs`: every rule re-reviewed. Only the store-walk
      rule assumed an unestablished precondition; the other three rules compare
      entailed equalities.
- [x] Audit of `check_proof` and `check_rup` (`tpt-solver-check/src/lrat.rs`).
      Reviewed for soundness: an Accept always comes from a conflict reached by unit
      propagation, and the empty clause is required at the end. Two findings, both
      fixed: repeated and tautological literals (see above), and an empty clause already
      in the formula was not treated as a conflict, so an UNSAT CNF with an empty
      clause got `checker: inconclusive`. Regression: `rup_empty_clause_in_database_is_accept`.
- [x] Blaster coverage. The BV generator never produced `bvmul`, `bvudiv` or
      `bvurem`, so the oracle had never tested those circuits. It now does, and
      widths go up to 6 (at most 2^12 assignments per problem). Mutation check: swapping
      `urem` for its quotient in the blaster is caught by the oracle. The blaster is
      covered by the oracle at widths ≤ 6, not by a line-by-line audit.
- [x] Z3 differential at widths 7–16: `differential_bv_wide_vs_z3_when_available`
      (80 cases in the normal suite) and the ignored 4000-case `bv_wide_vs_z3_long`
      (passed: 4000 decided, all matching Z3, none undecided).
      Each third of the cases pins one `mul`, `udiv` or `urem` result to a constant,
      because random terms rarely expose a wrong divider. A deliberately wrong `urem`
      is caught by the targeted cases (random cases alone did not catch it).
- [~] Wrong SAT models are downgraded to `Unknown` by `solve_bv`'s self-check, so a
      differential test quietly skips them. The wide test asserts that at most 10% are
      undecided. Checked: BV is covered by `raw_sat_model_passes_self_check` (bv.rs
      oracle), which inspects the raw SAT model before `solve_bv`'s self-check, on
      widths 1–3 with up to two variables. LRA is not masked: a bad model gives a
      non-Accept verdict, and the test requires Accept. AX is masked: a failed
      `build_model` self-check becomes `Stuck`, so the case counts as undecided. This
      is by design, since an incomplete model construction is "could not decide".
      The signal for it is the Z3 ratchet (11 of 40 undecided), not a raw-model check.
- [~] Audit of the BV blaster (`tpt-solver-core/src/bv.rs`) for widths above 16. The Z3
      differential reaches 128 (`differential_bv_high_width_vs_z3_when_available` at 17–64 in
      the normal suite; `bv_high_width_vs_z3_long` at 17–128, ignored). A manual read of the
      width-boundary code found no fault: the evaluator's masks and shifts (`mask`, `Shl`,
      `Lshr`, `Shift`, `Extract`, `Concat`), the barrel shifter, the restoring divider (w+1
      partial remainder), the multiplier's truncated partial products, the ripple adder and
      `ult_lit`. Not yet read: the `sub`/`neg` and `slt` lowering paths at width 128.
- [x] Change the Phase 5 audit note to say it predates the QF_AX fix.

### 9c — Array decidability (design first, no code yet)
The engine has no extensionality and no case split on index equality, so some
QF_AX problems return `unknown` after the fix. Design options:
- **Extensionality with Skolem witnesses.** For an asserted `a != b`, introduce a
  fresh element `k` and assert `select(a, k) != select(b, k)`. The checker must
  validate the Skolem instance, so it needs a new `AxFact::Extensionality` variant
  with the two arrays and the fresh index term. Sound because the Skolem index is
  a fresh constant and the instance is valid for any model.
- **Case split on index equality for the walk.** Branch on `i = j` and `i != j`
  when neither is entailed. This recovers the walk without assuming distinctness,
  but the certificate then needs a case tree, which is a larger change to the
  format and to the checker.
- **Recommendation:** Skolem extensionality first. It is the smaller change, keeps
  the certificate flat, and covers `ArraysDistinct`. The case split can follow if
  benchmarks show it is needed.
- [x] Measured: the AX differential (`differential_array_vs_z3_when_available`) was
      37 of 40 undecided. The skipped cases were not compared with Z3, so the earlier
      "all match Z3" result covered only 3 cases. A ratchet now fails the test if more
      than 37 are undecided.
- [x] Skolem extensionality prototype: one fresh witness index per asserted
      `ArraysDistinct`, with the checker validating each witness against the input.
      Result: no change at all (still 37 of 40 undecided), so it was reverted.
      Reason: the undecided cases need a case split on whether an index equals a store
      index. Example: `a = store(a, 2, select(a, 2))` shows `a` is unchanged only in the
      branch where the index is 2. The engine has no case split, so extensionality
      alone cannot decide them.
- [x] Index case splits, option 2 (flat split fact). Implemented as
      `AxFact::SplitOnEquality { i, j, equal, distinct }`: the problem is UNSAT if it
      is UNSAT with `i = j` added and UNSAT with `i != j` added. Each branch is a
      full refutation, checked by the same closure checker, with no nested splits.
      Witnesses from `ArraysDistinct` are validated once at the top level and become
      extra `ElemsDistinct` assertions. If no split refutes, the engine falls back to
      the input alone, so a satisfiable answer does not depend on the witness.
      Result: AX differential 37 of 40 undecided before, 35 after. The ratchet is now
      35. The witness oracle (300 cases) passes.
- [x] Measured the 35 undecided AX cases before choosing a fix. 33 of 35 are
      satisfiable (Z3), so the bottleneck is model construction, not refutation. The
      split work above only helps the 2 unsatisfiable ones. This corrects the earlier
      assumption.
- [x] Model construction fixes (`build_model`, `array_defaults`): array contents are a
      fixpoint over classes; store classes inherit their base's entries and flow their
      entries back down to the base; a read through a store also reads the base, when
      the index differs; store and base share a default group (union-find); the
      self-check still rejects any inconsistent model. The AX differential goes from 35
      to 28 undecided; the ratchet is 28.
- [x] Diagnosed the remaining conflicts by printing them. The model builder gives every
      unmerged index class a distinct value. A satisfying model can make two of them
      equal, and the builder cannot. The engine already records those open index pairs
      (the walks it skipped). Fix: search over the equalities of up to 4 open pairs,
      adding each chosen equality and building a model. The self-check runs against
      the extended assertions, which imply the input, so any model accepted is valid.
      The AX differential goes from 28 to 18 undecided; the ratchet is 18.
- [x] Measured the 18 remaining undecided AX cases. 16 of them are satisfiable.
      Raising the open-pair cap from 4 to 6 or 8, with walk pairs only, changed nothing.
      Adding index terms of the input as candidate pairs helped: cap 4 gives 17, cap 8
      gives 12, cap 12 gives 11. Cap 8 is the default (at most 256 closure passes per
      problem, and the search stops at the first model). Cap 12 would be up to 4096.
- [x] Tried two search orders for the pair choices. Single and paired equalities over
      all candidates: 13 undecided, worse. All subsets of the first 8 candidates, cheapest
      first: 11 undecided, the same cost as before (at most 256 passes), so it is kept.
      The gain from subset size 3 and up is what remains to be explained.
- [ ] The 11 remaining cases are self-referential: an array equal to a store over its
      own entries, where a model needs element values to coincide in a way that no
      single pair of index terms gives. Next: a bounded search over small element
      valuations, or a different model construction for self-referential stores.
- [ ] Remaining AX undecided cases involve several array variables and array
      equalities whose sides are stores (for example
      `ArraysEqual(store(store(a1, 2, 2), v, sel(a0, v)), a0)`). Those need reasoning
      about array equality through stores, and more than one split pair. Next:
      measure which shape is most common among the 35, then add the rule for it.
- [x] Each AX split branch currently costs a full closure pass. Watch the fuel use
      on the wide AX generator before raising the case count. Measured: the 40-case
      AX differential gives 11 undecided at both 200k and 2M fuel, so the undecided
      cases are stuck, not out of fuel. Raising fuel will not reduce them. The
      differential runs in about 6 s, so it is cheap to add cases.

## Phase 8 — QF_LIA and lazy DPLL(T)

Design note: [docs/internal/dpllt.md](docs/internal/dpllt.md). Not committed yet.

- [x] Review the QF_LRA architecture and plan the DPLL(T) refactor (see the design note)
- [x] Theory-solver trait: `assert_lit`, `propagate`, `check`, `trail_len`, `backtrack`,
      with conflicts that carry Farkas certificates (`tpt-solver-core/src/theory.rs`)
- [x] QF_LRA as a theory under DPLL(T), lazy: `tpt-solver-core/src/dpllt.rs`. Boolean
      structure over linear atoms is decided, and the kernel checks each lemma
      (`tpt-solver-check/src/dpllt.rs`). No theory propagation yet
- [x] Integer variables and linear-constraint representation (`Int` symbols; GCD
      tightening and integer negation in `theory.rs`)
- [x] Branch and bound on top of Simplex (`dpllt::solve` adds split atoms)
- [x] Cutting planes (Gomory). Chvátal–Gomory cuts from the tableau row of a fractional
      coordinate, certified by their multipliers and re-derived by the kernel
      (`theory.rs`, `gomory_cut`; `tpt-solver-check/src/dpllt.rs`, `check_gomory_lemma`).
      Branch and bound remains the fallback. Unbounded problems can still end `unknown`
- [~] Bounds propagation and GCD/divisibility tests. GCD tightening of each literal is
      done. Bounds propagation is not
- [x] `div` and `mod` by constants, with SMT-LIB Euclidean semantics
      (`parsers/smtlib2.rs`, `linear`)
- [x] Theory conflict explanations: the minimal infeasible subset, with its Farkas
      certificate (`theory.rs`, `minimal_infeasible`)
- [x] Model extraction for integers. Models are checked for integrality by the kernel
- [x] Tests: `tpt-solver/tests/lia.rs` covers the rounding gap, parity, `i32` bounds,
      `div`/`mod` with negative divisors, `usize` bounds, and Int/Real mixing. A 400-case brute-force
      differential runs with no external tools, and a Z3 differential runs when `z3`
      is on `PATH`
- [x] Differential test against Z3 offline (`lia_agrees_with_z3...`)
- [x] Fourier–Motzkin fix: dominated rows are pruned, so the fuel no longer runs out
      on small systems (`lra.rs`, `prune_dominated`)
- [x] BV simplification before bit-blasting: constant folding and identities, applied in
      `blast_bv` and `blast_formulas` (`bv_simplify.rs`). Tested by value preservation
      on every input at widths 1–3, and by a measured reduction in clause count
- [ ] Tag a release with LIA and BV. Not done: tagging needs a commit, and the push
      needs your go-ahead
