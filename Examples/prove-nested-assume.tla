\* ASSUME/PROVE in nested position, discharged by
\* `tla prove`:
\*   swift run tla prove Examples/prove-nested-assume.tla
\*   (exit 0)
\* ASSUME/PROVE is not a general expression (a
\* definition body stays a parse error, as in SANY);
\* the nested positions are an assumption item inside
\* another ASSUME list and a SUFFICES step, and this
\* prover also accepts it as a BY/USE expression fact.
\* A nested ASSUME/PROVE states the implication (and,
\* for NEW CONSTANT, the quantification) it reads as:
\* its assumptions enter only that subproof's context
\* and never leak out.
---- MODULE ProveNestedAssume ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x >= 0

\* SUFFICES ASSUME: the statement Init /\ [][Next]_x
\* => []Inv must imply the goal (unfolding Spec), and
\* the remaining steps prove []Inv under the assumed
\* Init and Next.
THEOREM Spec => []Inv
PROOF
<1> SUFFICES ASSUME Init, [][Next]_x PROVE []Inv
  PROOF OBVIOUS
<1>1. Init => Inv
  PROOF OBVIOUS
<1>2. ASSUME Inv, [Next]_x PROVE Inv'
  PROOF OBVIOUS
<1> QED
  PROOF BY <1>1, <1>2

\* A nested ASSUME/PROVE as an assumption item: the
\* nested implication and its antecedent, also
\* assumed, close the goal by modus ponens.
THEOREM ASSUME ASSUME x >= 1 PROVE x >= 2, x >= 1
  PROVE x >= 2
PROOF OBVIOUS

\* The same nested statement as a BY fact: discharged
\* from the context before it may be assumed.
THEOREM ASSUME x >= 1 PROVE x + 1 >= 2
PROOF BY ASSUME x >= 1 PROVE x + 1 >= 2

\* NEW CONSTANT inside a nested ASSUME/PROVE is bound
\* there; the quantified fact is discharged by
\* introducing the binder.
THEOREM ASSUME x >= 1 PROVE x + 1 >= 2
PROOF BY ASSUME NEW CONSTANT n \in Nat PROVE n + 1 >= 1
====
