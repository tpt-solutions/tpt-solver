# Input formats and theories

## DIMACS CNF

Standard `p cnf` input. Clauses end in `0`, and a missing final `0` is tolerated.
The variable count may be larger than the header declares. Inputs above the
per-variable, per-clause, or per-clause-length caps are rejected.

## SMT-LIB2

The parser accepts these theories. The engine is chosen from the content. A script
with an `Int` symbol goes to the integer path. Otherwise a conjunction of linear
comparisons goes to LRA, and Boolean structure over linear atoms goes to lazy DPLL(T).
After that come bit-vectors, arrays, and propositional.

| Theory | Supported |
|--------|-----------|
| QF_LRA | Linear real arithmetic. `+ - *`, where `*` and `/` take a constant operand. Strict `<` and `>` are exact. Boolean structure (`or`, `ite`, `=>`, negated comparisons) over linear atoms is decided by lazy DPLL(T). |
| QF_LIA | Linear integer arithmetic, with `div` and `mod` by constants (SMT-LIB Euclidean semantics). Decided by lazy DPLL(T) with branch and bound. Integer symbols are never treated as reals. A script that mixes `Int` and `Real` symbols is rejected. Models and theory lemmas are checked by the kernel. Gomory cuts are not implemented, so some problems may return `unknown`. UNSAT proofs are not exported yet for this theory. |
| QF_BV | Fixed-width vectors of up to 128 bits. Bitwise and arithmetic operators, shifts by a constant or a variable amount, `concat`, and `extract`. |
| QF_AX | Ground equalities and disequalities over arrays and elements. Arrays range over an unbounded index universe, so two arrays are distinct when they differ at some index. The answer is decided when the congruence closure or the model settles the question, and is `unknown` otherwise. |
| QF_SAT | Propositional connectives, lowered to CNF by Tseitin encoding. |

Commands are handled as follows. `set-logic`, `set-option`, `declare-fun`,
`declare-const`, `assert`, `check-sat`, `check-sat-assuming`, `get-model`, `push`, `pop`,
and `exit` are supported. `push` and `pop` scope the assertions. A single report takes one
`check-sat`, and a script with several is rejected. QF_BV scripts can be answered query by
query through `reference::solve_bv_script`. `reset`, `reset-assertions`, `define-fun`,
`define-sort`, `declare-sort`, and `get-value` are rejected with an error rather than ignored.

## LP-MPS

Free-format MPS with `ROWS`, `COLUMNS`, `RHS`, `RANGES`, `BOUNDS`, and `ENDATA`.
The problem is lowered to the same linear constraint system as SMT-LIB2 LRA. The
objective is dropped, so this is a feasibility engine and not an optimizer.
