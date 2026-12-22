\* USE/HIDE context steps, discharged by `tla prove`:
\*   swift run tla prove Examples/prove-use-hide.tla  (exit 0)
\* USE adds facts and definitions to the context for the
\* rest of the proof sequence -- an expression fact is
\* discharged first, a named fact must already be proved
\* -- and HIDE removes them, which only narrows the
\* search. Definitions start usable, so USE DEF is what
\* undoes a HIDE DEF.
---- MODULE ProveUseHide ----
EXTENDS Integers
VARIABLE state, x
vars == <<state, x>>
Init == state = "running" /\ x = 0
Finish == state = "running" /\ state' = "done" /\ x' = x
Next == Finish
Spec == Init /\ [][Next]_vars
FairSpec == Spec /\ WF_vars(Finish)
Inv == x >= 0

\* The lemma is not in context until USE brings it in;
\* modus ponens with the assumed FairSpec then closes
\* the QED goal.
LEMMA Finishes == FairSpec => <>(state = "done")
PROOF OBVIOUS

THEOREM ASSUME FairSpec PROVE <>(state = "done")
PROOF
<1> USE Finishes
<1> QED
  PROOF OBVIOUS

\* An expression fact is discharged from the context
\* before it may be assumed, and facts chain in list
\* order.
THEOREM ASSUME NEW CONSTANT n, n >= 0 PROVE n + 2 >= 2
PROOF
<1> USE n + 1 >= 1, n + 2 >= 2
<1> QED
  PROOF OBVIOUS

\* HIDE folds a definition; USE DEF unfolds it again.
\* (With the HIDE alone the QED goal would be unproven:
\* Inv would be an opaque proposition.)
THEOREM ASSUME x >= 0 PROVE Inv
PROOF
<1> HIDE DEF Inv
<1> USE DEF Inv
<1> QED
  PROOF OBVIOUS

\* A discharged step fact can be hidden and brought
\* back the same way.
THEOREM ASSUME FairSpec PROVE <>(state = "done")
PROOF
<1>1. FairSpec => <>(state = "done")
  PROOF OBVIOUS
<1> HIDE <1>1
<1> USE <1>1
<1> QED
  PROOF OBVIOUS
====
