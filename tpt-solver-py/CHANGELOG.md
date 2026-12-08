# Changelog

All notable changes to the `tpt-solver-py` Python package are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

This package is not published to PyPI yet. It is built from source with maturin.

## [Unreleased]

### Added

- **Python bindings** for the certified solver: `solve`, `solve_cnf`, and `check`, with results
  returned as a `dict` that carries the checker's verdict.
- **`__version__`** on the `tpt_solver` module.
- **Wheel build in CI** with maturin, and a pytest suite that runs on the built wheel.

### Changed

- A script with several `check-sat` commands is reported as an error. SMT-LIB2 `push` and `pop`
  scope the assertions.
- **PyO3 upgraded**, and the wheel is built by the Python workflow in CI.
- **Rust dependencies** were updated by Dependabot.
