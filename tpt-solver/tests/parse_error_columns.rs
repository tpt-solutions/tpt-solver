//! Parse errors report the 1-based line and column of the command they are
//! about. For SMT-LIB2 that is the command's opening parenthesis. DIMACS and
//! MPS report a line only, so their column is `0`.

use tpt_solver::parsers::smtlib2::parse_script_located;

#[test]
fn smtlib_error_points_at_the_command_parenthesis() {
    // Line 3 starts with two spaces, so the bad `(assert)` opens at column 3.
    let src = "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 4))\n  (assert)\n";
    let err = parse_script_located(src).expect_err("an assert with no body must fail");
    assert_eq!(err.line, 3);
    assert_eq!(err.column, 3);
}

#[test]
fn smtlib_error_columns_count_characters_not_bytes() {
    // A multi-byte character sits before the bad command on the same line. The
    // command opens at character 22 (byte 23).
    let src = "(set-info :note \"é\") (assert)\n";
    let err = parse_script_located(src).expect_err("an assert with no body must fail");
    assert_eq!(err.line, 1);
    assert_eq!(err.column, 22);
}

#[test]
fn whole_document_errors_have_no_column() {
    let err = parse_script_located("(assert").expect_err("unbalanced input must fail");
    assert_eq!(err.line, 0);
    assert_eq!(err.column, 0);
}
