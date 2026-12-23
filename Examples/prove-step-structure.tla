\* Step-structure checking, discharged by `tla prove`:
\*   swift run tla prove Examples/prove-step-structure.tla
\*   (exit 0)
\* TAKE introduces only binders of a universal goal,
\* WITNESS supplies only witnesses for an existential
\* goal, PICK introduces names only from a discharged
\* or assumed existential, CASE steps close a goal only
\* when their assumptions are exhaustive, and DEFINE
\* may not shadow a name already in scope. A step that
\* does not match the goal or context it stands in is
\* an unproven obligation naming the problem, and
\* leaves the goal and context unchanged.
---- MODULE ProveStepStructure ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x >= 0

\* TAKE against a universal goal, renamed.
THEOREM \A n \in Nat : n + 1 >= 1
PROOF
<1> TAKE m \in Nat
<1> QED

\* WITNESS for an existential goal; the membership
\* `x \in Nat` is discharged from the assumption.
THEOREM ASSUME x >= 3 PROVE \E n \in Nat : n >= 3
PROOF
<1> WITNESS x \in Nat
<1> QED

\* PICK from an assumed existential, then WITNESS the
\* picked name back.
THEOREM ASSUME \E n \in Nat : n > 3
  PROVE \E m \in Nat : m > 3
PROOF
<1> PICK n \in Nat : n > 3
<1> WITNESS n \in Nat
<1> QED

\* Exhaustive CASE steps close the goal at QED;
\* either case alone would not.
THEOREM \E n \in Nat : n = x \/ n = 0 - x
PROOF
<1>1. CASE x >= 0
  PROOF
  <2> WITNESS x \in Nat
  <2> QED
<1>2. CASE x < 0
  PROOF
  <2> WITNESS 0 - x \in Nat
  <2> QED
<1> QED
  PROOF BY <1>1, <1>2

\* A fresh DEFINE; `DEFINE x == 5` would shadow the
\* variable and prove nothing.
THEOREM 2 = 2
PROOF
<1> DEFINE Two == 2
<1>1. Two = 2
  PROOF OBVIOUS
<1> QED
  PROOF BY <1>1
====
