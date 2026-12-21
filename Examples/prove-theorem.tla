\* THEOREM/PROOF proof syntax, discharged by `tla prove`:
\*   swift run tla prove Examples/prove-theorem.tla   (exit 0)
\* The structured proof decomposes into obligations: the
\* initial step and the preservation step are discharged by
\* the linear fragment / induction, and the QED step closes
\* the theorem from them. An OMITTED step would be reported
\* as an unproven obligation (exit 3), never as proved.
---- MODULE ProveTheorem ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x >= 0
THEOREM InvariantHolds == Spec => []Inv
PROOF
<1>1. Init => Inv
  PROOF BY DEF Init, Inv
<1>2. Inv /\ [Next]_x => Inv'
  PROOF BY DEF Next, Inv
<1> QED
  PROOF BY <1>1, <1>2
====
