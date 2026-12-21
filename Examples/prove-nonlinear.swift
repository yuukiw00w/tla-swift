// Nonlinear induction, discharged by the SMT backend.
// y >= x * x is preserved by x += 1, y += 2 * x + 1 only
// through the nonlinear hypothesis, so the linear fragment
// reports undecided (exit 3):
//   swift run tla prove Examples/prove-nonlinear.swift
// With an SMT solver installed (z3/cvc5 on PATH or
// $TLA_SMT_SOLVER), --smt proves it, no state bound:
//   swift run tla prove --smt Examples/prove-nonlinear.swift
//   (exit 0)
var x = 0
var y = 0

func step() {
    y += 2 * x + 1
    x += 1
}

func aboveSquare() -> Bool { y >= x * x }
