//! End-to-end tests of the QF_LIA and Boolean-over-linear-atoms path (lazy DPLL(T)).
//!
//! Every answer goes through the kernel, so a test that expects `Accept` also checks
//! the model or the lemmas. The random cases compare against brute force over a box
//! (no external tools) and, when `z3` is on `PATH`, against Z3.

use std::process::Command;

use tpt_solver::prelude::*;

fn run(script: &str) -> Report {
    match solve_str(script, Format::SmtLib2, &Options::default()) {
        Ok(report) => report,
        Err(e) => panic!("solve_str failed on:\n{script}\n{e}"),
    }
}

fn expect(script: &str, claim: SolveResult) {
    let r = run(script);
    assert_eq!(r.claim, claim, "claim for:\n{script}");
    assert_eq!(r.verdict, Outcome::Accept, "kernel verdict for:\n{script}");
}

#[test]
fn integer_gap_is_unsat_but_real_is_sat() {
    // No integer lies strictly between 0 and 1.
    expect(
        "(set-logic QF_LIA)(declare-const x Int)\
         (assert (> x 0))(assert (< x 1))(check-sat)",
        SolveResult::Unsat,
    );
    expect(
        "(set-logic QF_LRA)(declare-const x Real)\
         (assert (> x 0))(assert (< x 1))(check-sat)",
        SolveResult::Sat,
    );
}

#[test]
fn parity_equation_is_unsat_over_integers() {
    expect(
        "(set-logic QF_LIA)(declare-const x Int)(assert (= (* 2 x) 1))(check-sat)",
        SolveResult::Unsat,
    );
    expect(
        "(set-logic QF_LRA)(declare-const x Real)(assert (= (* 2 x) 1))(check-sat)",
        SolveResult::Sat,
    );
}

#[test]
fn integer_model_is_reported_as_integers() {
    let r = run(
        "(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)\
         (assert (= (+ (* 3 x) (* 3 y)) 6))(assert (> x 1))(check-sat)",
    );
    assert_eq!(r.claim, SolveResult::Sat);
    assert_eq!(r.verdict, Outcome::Accept);
    assert_eq!(r.theory, Theory::Lia);
    let Some(Model::Named(pairs)) = r.model else {
        panic!("expected a named model");
    };
    for (name, value) in pairs {
        assert!(
            value.parse::<i64>().is_ok(),
            "{name} = {value} is not an integer"
        );
    }
}

#[test]
fn disjunction_over_reals_is_decided() {
    // x <= 0 or x >= 5, with 1 <= x <= 4: unsatisfiable over the reals.
    expect(
        "(set-logic QF_LRA)(declare-const x Real)\
         (assert (or (<= x 0) (>= x 5)))(assert (<= 1 x))(assert (<= x 4))(check-sat)",
        SolveResult::Unsat,
    );
    expect(
        "(set-logic QF_LRA)(declare-const x Real)\
         (assert (or (<= x 0) (>= x 5)))(assert (<= 6 x))(check-sat)",
        SolveResult::Sat,
    );
}

#[test]
fn div_and_mod_follow_smtlib_euclidean_semantics() {
    // -7 = (-2) * 4 + 1 with 0 <= 1 < 2.
    expect(
        "(set-logic QF_LIA)(declare-const x Int)\
         (assert (= x (- 7)))(assert (= (div x (- 2)) 4))(assert (= (mod x (- 2)) 1))(check-sat)",
        SolveResult::Sat,
    );
    expect(
        "(set-logic QF_LIA)(declare-const x Int)\
         (assert (= x (- 7)))(assert (= (mod x (- 2)) 0))(check-sat)",
        SolveResult::Unsat,
    );
    // Remainder is never negative: -7 mod 3 = 2.
    expect(
        "(set-logic QF_LIA)(declare-const x Int)\
         (assert (= x (- 7)))(assert (= (mod x 3) 2))(check-sat)",
        SolveResult::Sat,
    );
    expect(
        "(set-logic QF_LIA)(declare-const x Int)\
         (assert (= x (- 7)))(assert (< (mod x 3) 0))(check-sat)",
        SolveResult::Unsat,
    );
}

#[test]
fn i32_range_constraints() {
    expect(
        "(set-logic QF_LIA)(declare-const x Int)\
         (assert (<= (- 2147483648) x))(assert (<= x 2147483647))\
         (assert (> x 2147483647))(check-sat)",
        SolveResult::Unsat,
    );
    expect(
        "(set-logic QF_LIA)(declare-const x Int)\
         (assert (<= (- 2147483648) x))(assert (<= x 2147483647))\
         (assert (= x 2147483647))(check-sat)",
        SolveResult::Sat,
    );
}

#[test]
fn mixed_int_and_real_is_rejected_not_guessed() {
    let r = solve_str(
        "(set-logic QF_LIRA)(declare-const x Int)(declare-const y Real)\
         (assert (< x y))(check-sat)",
        Format::SmtLib2,
        &Options::default(),
    );
    assert!(
        r.is_err(),
        "mixed Int and Real must be an error, not an answer"
    );
}

// ---------------------------------------------------------------------------
// Random differential testing
// ---------------------------------------------------------------------------

struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + self.below((hi - lo + 1) as u64) as i64
    }
}

/// A linear atom `a*x + b*y <op> c`.
#[derive(Clone, Debug)]
struct Atom {
    a: i64,
    b: i64,
    op: &'static str,
    c: i64,
}

#[derive(Clone, Debug)]
enum Form {
    Atom(Atom),
    And(Vec<Form>),
    Or(Vec<Form>),
    Not(Box<Form>),
}

fn gen_form(rng: &mut Lcg, depth: u32) -> Form {
    if depth == 0 || rng.below(3) == 0 {
        const OPS: [&str; 5] = ["<=", "<", ">=", ">", "="];
        return Form::Atom(Atom {
            a: rng.range(-3, 3),
            b: rng.range(-3, 3),
            op: OPS[rng.below(5) as usize],
            c: rng.range(-6, 6),
        });
    }
    match rng.below(3) {
        0 => Form::And(vec![gen_form(rng, depth - 1), gen_form(rng, depth - 1)]),
        1 => Form::Or(vec![gen_form(rng, depth - 1), gen_form(rng, depth - 1)]),
        _ => Form::Not(Box::new(gen_form(rng, depth - 1))),
    }
}

fn eval(f: &Form, x: i64, y: i64) -> bool {
    match f {
        Form::Atom(at) => {
            let lhs = at.a * x + at.b * y;
            match at.op {
                "<=" => lhs <= at.c,
                "<" => lhs < at.c,
                ">=" => lhs >= at.c,
                ">" => lhs > at.c,
                _ => lhs == at.c,
            }
        }
        Form::And(v) => v.iter().all(|g| eval(g, x, y)),
        Form::Or(v) => v.iter().any(|g| eval(g, x, y)),
        Form::Not(g) => !eval(g, x, y),
    }
}

fn num(n: i64) -> String {
    if n < 0 {
        format!("(- {})", -n)
    } else {
        n.to_string()
    }
}

fn to_smt(f: &Form) -> String {
    match f {
        Form::Atom(at) => {
            let lhs = format!("(+ (* {} x) (* {} y))", num(at.a), num(at.b));
            format!("({} {} {})", at.op, lhs, num(at.c))
        }
        Form::And(v) => format!(
            "(and {})",
            v.iter().map(to_smt).collect::<Vec<_>>().join(" ")
        ),
        Form::Or(v) => format!(
            "(or {})",
            v.iter().map(to_smt).collect::<Vec<_>>().join(" ")
        ),
        Form::Not(g) => format!("(not {})", to_smt(g)),
    }
}

/// The script over the box `-3 <= x, y <= 3`, so brute force is exact.
fn box_script(f: &Form) -> String {
    format!(
        "(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)\
         (assert (<= (- 3) x))(assert (<= x 3))(assert (<= (- 3) y))(assert (<= y 3))\
         (assert {})(check-sat)",
        to_smt(f)
    )
}

fn brute_force_sat(f: &Form) -> bool {
    (-3..=3).any(|x| (-3..=3).any(|y| eval(f, x, y)))
}

#[test]
fn lia_agrees_with_brute_force_on_random_formulas() {
    let mut rng = Lcg(0x5eed_1234_abcd_0001);
    let mut sat_count = 0usize;
    let mut unsat_count = 0usize;
    for case in 0..400 {
        let f = gen_form(&mut rng, 3);
        let script = box_script(&f);
        let expected = brute_force_sat(&f);
        let r = run(&script);
        assert_eq!(
            r.verdict,
            Outcome::Accept,
            "case {case}: kernel did not accept\n{script}"
        );
        let want = if expected {
            SolveResult::Sat
        } else {
            SolveResult::Unsat
        };
        assert_eq!(
            r.claim, want,
            "case {case} disagrees with brute force\n{script}"
        );
        if expected {
            sat_count += 1;
        } else {
            unsat_count += 1;
        }
    }
    // Both answers must occur, or the generator is not testing anything.
    assert!(
        sat_count > 20 && unsat_count > 20,
        "sat {sat_count}, unsat {unsat_count}"
    );
}

fn z3_present() -> bool {
    matches!(
        Command::new("z3").arg("-version").output(),
        Ok(o) if o.status.success()
    )
}

/// Runs `z3` on a file and returns its verdict, `None` if it did not answer.
fn run_z3(script: &str, tag: &str) -> Option<SolveResult> {
    let dir = std::env::temp_dir();
    let path = dir.join(format!("tpt_lia_{}_{tag}.smt2", std::process::id()));
    std::fs::write(&path, script).ok()?;
    let out = Command::new("z3").arg("-T:30").arg(&path).output().ok()?;
    let _ = std::fs::remove_file(&path);
    let text = String::from_utf8_lossy(&out.stdout);
    match text.lines().map(str::trim).find(|l| !l.is_empty())? {
        "sat" => Some(SolveResult::Sat),
        "unsat" => Some(SolveResult::Unsat),
        _ => None,
    }
}

#[test]
fn lia_agrees_with_z3_on_random_formulas_when_available() {
    if !z3_present() {
        eprintln!("z3 not found on PATH; skipping the LIA differential against Z3");
        return;
    }
    let mut rng = Lcg(0x2468_ace0_1357_9bdf);
    for case in 0..60 {
        let f = gen_form(&mut rng, 3);
        let script = box_script(&f);
        let Some(z3) = run_z3(&script, &format!("{case}")) else {
            continue;
        };
        let r = run(&script);
        assert_eq!(r.verdict, Outcome::Accept, "case {case}\n{script}");
        assert_eq!(r.claim, z3, "case {case} disagrees with Z3\n{script}");
    }
}

#[test]
fn usize_range_constraints() {
    // usize is 0 ..= 2^64 - 1.
    expect(
        "(set-logic QF_LIA)(declare-const x Int)\
         (assert (>= x 0))(assert (< x 0))(check-sat)",
        SolveResult::Unsat,
    );
    expect(
        "(set-logic QF_LIA)(declare-const x Int)\
         (assert (>= x 0))(assert (<= x 18446744073709551615))\
         (assert (> x 18446744073709551615))(check-sat)",
        SolveResult::Unsat,
    );
    expect(
        "(set-logic QF_LIA)(declare-const x Int)\
         (assert (>= x 0))(assert (<= x 18446744073709551615))\
         (assert (= x 18446744073709551615))(check-sat)",
        SolveResult::Sat,
    );
}
