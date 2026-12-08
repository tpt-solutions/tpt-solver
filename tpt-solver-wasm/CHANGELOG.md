# Changelog

All notable changes to the `tpt-solver-wasm` crate are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

This crate is not published to crates.io (`publish = false`). Its version follows the workspace.

## [Unreleased]

### Added

- **WebAssembly bindings** (`solve`, `check`) that return the same JSON as the `tpt-solver`
  command line's `--output json`.
- **Browser playground** (`web/index.html`) that runs the certified solver entirely in the
  browser. It is published with the project's documentation.
- **Build for the browser** with `wasm-pack build tpt-solver-wasm --target web`.

### Changed

- A script with more than one `check-sat` is reported as an error. SMT-LIB2 `push` and `pop`
  scope the assertions. See the `tpt-solver` changelog.
