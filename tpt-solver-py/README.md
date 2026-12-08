# tpt-solver for Python

Python bindings for the [tpt-solver](https://github.com/tpt-solutions/tpt-solver) SAT and SMT
suite. Every answer comes back with the verdict of an independent checker kernel, so you can tell
whether the solver's claim was verified. Trust a result only when its `checker` field is
`"accept"`.

```python
import tpt_solver

r = tpt_solver.solve_cnf([[1, 2], [-1, 3], [-2, 3], [-3]], proof=True, explain=True)
assert r["result"] == "unsat" and r["checker"] == "accept"
print(r["proof"])   # learned clauses, ending in the empty clause []
print(r["core"])    # indices of the clauses needed for the contradiction

r = tpt_solver.solve("(set-logic QF_LRA)(declare-fun x () Real)(assert (> x 1))(check-sat)")
print(r["result"], r["model"])   # "sat", then a dict with a value for "x"
```

Dual licensed under **MIT or Apache-2.0**, at your option. Copyright (c) 2026 TPT Solutions.

## Contents

- [Installation](#installation)
- [Functions](#functions)
- [The result dictionary](#the-result-dictionary)
- [Input formats](#input-formats)
- [Errors](#errors)
- [Examples](#examples)
- [Building from source](#building-from-source)
- [Testing](#testing)
- [Limitations](#limitations)
- [Status and versioning](#status-and-versioning)
- [Changelog](#changelog)
- [License](#license)

## Installation

The package is not yet on PyPI. Build it from a checkout with [maturin](https://www.maturin.rs/),
which compiles the Rust extension and installs it:

```sh
pip install maturin
cd tpt-solver-py
maturin develop --release   # installs into the active virtualenv
```

The package requires Python 3.9 or later. Prebuilt wheels are not yet published.

## Functions

All three functions are in the `tpt_solver` module.

### `solve(text, format="auto", fuel=10_000_000, proof=False, explain=False)`

Solves a problem given as text.

| Argument | Meaning |
|----------|---------|
| `text` | The problem: DIMACS CNF, SMT-LIB2, or LP-MPS. |
| `format` | `"auto"` (the default, detected from the contents), `"dimacs"`, `"smt2"`, or `"mps"`. |
| `fuel` | The engine's step budget. When it runs out the result is `"unknown"`. |
| `proof` | When true, attach the certificate for UNSAT answers. |
| `explain` | When true, attach the core: the clauses or constraints needed for UNSAT. |

### `solve_cnf(clauses, num_vars=None, fuel=10_000_000, proof=False, explain=False)`

Solves a CNF given as a list of clauses. Each clause is a list of nonzero DIMACS literals, where
`i` is variable `i` and `-i` is its negation.

`num_vars` defaults to the largest variable mentioned. A larger value declares extra variables,
which the model then covers.

### `check(problem, proof, format="auto") -> str`

Checks a proof against its problem, without solving. Returns `"accept"`, `"reject"`, or
`"inconclusive"`.

- `problem` is the problem text, in the same formats as `solve`.
- `proof` is the certificate as text. For CNF problems it is one clause per line, each clause's
  literals followed by `0`, ending with a bare `0` line for the empty clause. For example, the proof
  `"0\n"` says the empty clause follows directly.

A `"reject"` means the proof does not establish the claim it is meant for, which is a bug report
for the engine. An `"inconclusive"` means the checker could not decide, so do not trust the proof
either.

## The result dictionary

`solve` and `solve_cnf` return a `dict` with these keys:

| Key | Type | Meaning |
|-----|------|---------|
| `result` | `str` | `"sat"`, `"unsat"`, or `"unknown"`. |
| `checker` | `str` | `"accept"`, `"reject"`, or `"inconclusive"`. Trust the result only when this is `"accept"`. |
| `theory` | `str` | The decision procedure that ran, such as `"CNF"`. |
| `model` | `list`, `dict`, or `None` | On SAT, the model. For CNF it is a list of signed literals, such as `[1, -2]`. For SMT it is a dict from variable name to value. |
| `proof` | `list` or `None` | With `proof=True` on UNSAT: for CNF, the learned clauses as lists of literals ending in `[]`; for LRA, a list of `(constraint_index, multiplier)` pairs. |
| `core` | `list` or `None` | With `explain=True` on UNSAT: the indices of the clauses or constraints that are needed. |
| `stats` | `dict` | `variables`, `constraints`, and `elapsed_ms`. |

The module also exposes `__version__`.

## Input formats

| Format | Used for |
|--------|----------|
| `"dimacs"` | DIMACS CNF text, `p cnf ...`. |
| `"smt2"` | SMT-LIB2 scripts. The supported theories are QF_LRA, QF_BV, QF_AX, and propositional. |
| `"mps"` | Free-format LP-MPS. This is feasibility only: the objective row is dropped. |
| `"auto"` | Detects the format from the contents. |

## Errors

Malformed input raises `ValueError`. So does an unknown format name, and so does a literal of `0` in
`solve_cnf`. A `checker` of `"reject"` or `"inconclusive"` is returned normally, not raised, so
always check it.

## Examples

Check a proof you already have. Here the proof is the empty clause, which is a valid certificate
for a problem that contains the unit clauses `1` and `-1`:

```python
import tpt_solver

problem = "p cnf 1 2\n1 0\n-1 0\n"
verdict = tpt_solver.check(problem, "0\n", format="dimacs")
print(verdict)   # "accept"
```

Solve an SMT-LIB2 problem and read the named model:

```python
script = "(set-logic QF_LRA)(declare-fun x () Real)(assert (> x 1))(check-sat)"
r = tpt_solver.solve(script, format="smt2")
if r["result"] == "sat" and r["checker"] == "accept":
    print(r["model"])
```

Solve a bit-vector contradiction:

```python
script = (
    "(set-logic QF_BV)(declare-fun a () (_ BitVec 4))"
    "(assert (= a #x3))(assert (= a #x7))"
)
r = tpt_solver.solve(script)
assert r["result"] == "unsat" and r["checker"] == "accept"
```

## Building from source

The extension is built with maturin. The Python package metadata is in `pyproject.toml`, and the Rust
crate is `tpt-solver-py`.

```sh
maturin build --release --out wheels   # build a wheel without installing
maturin develop --release              # build and install into the active virtualenv
```

## Testing

```sh
pip install maturin pytest
maturin develop --release
python -m pytest tests -v
```

The tests check that certified UNSAT answers include a proof and a core, that SAT models are
returned and accepted, that the DIMACS format is detected from the contents, that SMT-LIB2 and
bit-vector problems solve, that a bogus proof is rejected while a genuine one is accepted, and that
malformed input raises `ValueError`.

CI builds the wheel on several Python versions and runs this suite.

## Limitations

- **No Python-side optimization or model enumeration.** The bindings return one answer per call.
- **One `check-sat` per script.** A script with several is reported as an error. The Rust
  `reference::solve_bv_script` answers each query separately.
- **`check` validates; it does not generate.** It checks a proof you supply. To get a proof, call
  `solve` or `solve_cnf` with `proof=True`.
- **Same limits as the Rust crates.** Bit-vectors are at most 128 bits wide, arrays are QF_AX ground
  problems, and linear arithmetic is over the reals. See the
  [core crate's limitations](https://github.com/tpt-solutions/tpt-solver/blob/master/tpt-solver-core/README.md#limitations).
- **Not published yet.** The package is built from source only.

## Status and versioning

The package is at version `0.1.0`, and the API is not yet stable. Until 1.0, minor releases may make
breaking changes, and each one will be recorded in the [changelog](#changelog).

## Changelog

Changes are recorded in [CHANGELOG.md](https://github.com/tpt-solutions/tpt-solver/blob/master/tpt-solver-py/CHANGELOG.md),
which follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## License

Licensed under either of

* Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
* MIT license ([LICENSE-MIT](LICENSE-MIT))

at your option.
