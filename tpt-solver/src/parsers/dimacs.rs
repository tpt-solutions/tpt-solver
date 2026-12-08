//! DIMACS CNF parser.
//!
//! Parses the standard DIMACS SAT format:
//!
//! ```text
//! c comment
//! p cnf <variables> <clauses>
//! 1 -3 0
//! 2 3 -1 0
//! ```
//!
//! Clauses are terminated by `0`; clauses may span multiple lines and comments may
//! appear anywhere. The parser is lenient about a missing `p` header (it infers the
//! variable count from the largest literal) and expands the declared count if a
//! literal exceeds it, since some generators are sloppy. It never panics on bad
//! input — it returns [`DimacsError`].

use crate::parsers::Located;
use crate::reference::Problem;
use std::error::Error;
use std::fmt;

/// Largest variable count accepted. The solver and checker allocate per-variable
/// state up front, so an unbounded count (e.g. a literal near `i32::MAX`) would
/// exhaust memory before any search starts.
pub const MAX_VARIABLES: u32 = 10_000_000;

/// Largest clause count accepted, bounding the clause database built up front.
pub const MAX_CLAUSES: usize = 10_000_000;

/// Longest clause accepted, bounding a single clause's allocation.
pub const MAX_CLAUSE_LEN: usize = 1_000_000;

/// Error produced while parsing a DIMACS CNF stream.
#[derive(Debug)]
pub enum DimacsError {
    /// No `p cnf` header was found and no literals were present.
    MissingHeader,
    /// The `p` line was malformed (not `p cnf <n> <m>`).
    InvalidHeader,
    /// A non-integer token appeared where an integer was expected.
    ExpectedInteger(std::num::ParseIntError),
    /// The header or a literal declares more than [`MAX_VARIABLES`] variables.
    TooManyVariables(u32),
    /// The input has more than [`MAX_CLAUSES`] clauses.
    TooManyClauses,
    /// A clause has more than [`MAX_CLAUSE_LEN`] literals.
    ClauseTooLong,
}

impl fmt::Display for DimacsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DimacsError::MissingHeader => write!(f, "DIMACS: missing 'p cnf' header"),
            DimacsError::InvalidHeader => write!(
                f,
                "DIMACS: invalid problem line (expected 'p cnf <vars> <clauses>')"
            ),
            DimacsError::ExpectedInteger(e) => write!(f, "DIMACS: expected integer literal: {}", e),
            DimacsError::TooManyVariables(n) => write!(
                f,
                "DIMACS: {} variables exceeds the limit of {}",
                n, MAX_VARIABLES
            ),
            DimacsError::TooManyClauses => {
                write!(f, "DIMACS: more than {} clauses", MAX_CLAUSES)
            }
            DimacsError::ClauseTooLong => {
                write!(f, "DIMACS: clause longer than {} literals", MAX_CLAUSE_LEN)
            }
        }
    }
}

impl Error for DimacsError {}

impl From<std::num::ParseIntError> for DimacsError {
    fn from(e: std::num::ParseIntError) -> Self {
        DimacsError::ExpectedInteger(e)
    }
}

/// Parse a DIMACS CNF document into a [`Problem`].
/// Errors carry no line number; use [`parse_dimacs_located`] for that.
pub fn parse_dimacs(input: &str) -> Result<Problem, DimacsError> {
    parse_dimacs_located(input).map_err(|e| e.error)
}

/// Like [`parse_dimacs`], but the error records the 1-based line it was found on
/// (`line == 0` for errors about the whole document, such as a missing header).
pub fn parse_dimacs_located(input: &str) -> Result<Problem, Located<DimacsError>> {
    let mut var_count: u32 = 0;
    let mut header_seen = false;
    let mut clauses: Vec<Vec<i32>> = Vec::new();
    let mut current: Vec<i32> = Vec::new();
    let mut max_var: u32 = 0;

    let mut process = |line: &str| -> Result<(), DimacsError> {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            return Ok(());
        }
        if trimmed.starts_with('c') {
            return Ok(());
        }
        if trimmed.starts_with('p') {
            let parts: Vec<&str> = trimmed.split_whitespace().collect();
            if parts.len() != 4 || parts[1] != "cnf" {
                return Err(DimacsError::InvalidHeader);
            }
            var_count = parts[2].parse()?;
            if var_count > MAX_VARIABLES {
                return Err(DimacsError::TooManyVariables(var_count));
            }
            // The clause count in the header is informational; we derive the true
            // count from the terminators actually present.
            header_seen = true;
            return Ok(());
        }

        for tok in trimmed.split_whitespace() {
            let lit: i32 = tok.parse()?;
            if lit == 0 {
                // Terminator: close the current clause (an empty clause is a valid
                // UNSAT marker and is kept as an empty Vec).
                if clauses.len() >= MAX_CLAUSES {
                    return Err(DimacsError::TooManyClauses);
                }
                clauses.push(std::mem::take(&mut current));
                current = Vec::new();
            } else {
                if current.len() >= MAX_CLAUSE_LEN {
                    return Err(DimacsError::ClauseTooLong);
                }
                let v = lit.unsigned_abs();
                if v > max_var {
                    max_var = v;
                }
                if v > var_count {
                    // Lenient: grow the declared count rather than reject.
                    if v > MAX_VARIABLES {
                        return Err(DimacsError::TooManyVariables(v));
                    }
                    var_count = v;
                }
                current.push(lit);
            }
        }
        Ok(())
    };
    for (idx, line) in input.lines().enumerate() {
        process(line).map_err(|error| Located {
            line: idx + 1,
            column: 0,
            error,
        })?;
    }

    if !current.is_empty() {
        // Some files omit the final `0`; treat the trailing run as a clause.
        if clauses.len() >= MAX_CLAUSES {
            return Err(Located {
                line: 0,
                column: 0,
                error: DimacsError::TooManyClauses,
            });
        }
        clauses.push(current);
    }

    if !header_seen && max_var == 0 {
        return Err(Located {
            line: 0,
            column: 0,
            error: DimacsError::MissingHeader,
        });
    }
    if !header_seen {
        var_count = max_var;
    }

    Ok(Problem { var_count, clauses })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_basic_cnf() {
        let input = "c a comment\np cnf 3 2\n1 -3 0\n2 3 -1 0\n";
        let p = parse_dimacs(input).unwrap();
        assert_eq!(p.var_count, 3);
        assert_eq!(p.clauses, vec![vec![1, -3], vec![2, 3, -1]]);
    }

    #[test]
    fn handles_comments_and_spanning_clauses() {
        let input = "p cnf 2 2\n1\n2 0\nc mid\n-1 -2 0\n";
        let p = parse_dimacs(input).unwrap();
        assert_eq!(p.clauses, vec![vec![1, 2], vec![-1, -2]]);
    }

    #[test]
    fn empty_clause_is_unsat_marker() {
        let input = "p cnf 1 1\n0\n";
        let p = parse_dimacs(input).unwrap();
        assert_eq!(p.clauses, vec![Vec::<i32>::new()]);
    }

    #[test]
    fn missing_header_infers_count() {
        let input = "1 -2 3 0\n";
        let p = parse_dimacs(input).unwrap();
        assert_eq!(p.var_count, 3);
        assert_eq!(p.clauses, vec![vec![1, -2, 3]]);
    }

    #[test]
    fn rejects_garbage_token() {
        let input = "p cnf 1 1\nx 0\n";
        assert!(parse_dimacs(input).is_err());
    }

    #[test]
    fn rejects_clause_length_over_limit() {
        let mut input = String::from("p cnf 1 1\n");
        input.push_str(&"1 ".repeat(MAX_CLAUSE_LEN + 1));
        input.push_str("0\n");
        assert!(matches!(
            parse_dimacs(&input),
            Err(DimacsError::ClauseTooLong)
        ));
    }

    #[test]
    fn rejects_variable_count_over_limit() {
        let header = format!("p cnf {} 0\n", MAX_VARIABLES + 1);
        assert!(matches!(
            parse_dimacs(&header),
            Err(DimacsError::TooManyVariables(_))
        ));
        let literal = format!("{} 0\n", i32::MAX);
        assert!(matches!(
            parse_dimacs(&literal),
            Err(DimacsError::TooManyVariables(_))
        ));
    }
}
