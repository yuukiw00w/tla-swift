\* SMT backend obligations: nonlinear arithmetic and
\* quantification over Int, outside the linear fragment.
\* With an SMT solver installed (z3/cvc5 on PATH or
\* $TLA_SMT_SOLVER), BY SMTT discharges them:
\*   swift run tla prove Examples/prove-smt.tla   (exit 0)
\* Without a solver they stay unproven (exit 3), never
\* proved. See docs/modeling.md, "SMT backend".
---- MODULE ProveSMT ----
EXTENDS Integers
THEOREM SquareNonnegative == \A i \in Int : i * i >= 0
PROOF BY SMTT
THEOREM ASSUME NEW CONSTANT n, NEW CONSTANT m
        PROVE n * n + m * m >= 2 * n * m
PROOF BY SMTT
====
