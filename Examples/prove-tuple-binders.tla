\* Tuple binders in TAKE, PICK, and WITNESS,
\* discharged by `tla prove`:
\*   swift run tla prove Examples/prove-tuple-binders.tla
\*   (exit 0)
\* A `<<a, b>> \in S` binder destructures its element,
\* so the step-structure checks apply componentwise:
\* shape and domain must match the goal or existential
\* fact (renaming components is allowed), every
\* introduced component name must be fresh, and the
\* tuple membership that enters the context decomposes
\* over a product set or a set of tuples in the prover
\* fragment.
---- MODULE ProveTupleBinders ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x >= 0
Pairs == Nat \X Nat

\* TAKE against a universal goal, components renamed;
\* the domain is written through a definition on the
\* goal side and spelled out in the step.
THEOREM \A <<a, b>> \in Pairs : a + b >= 0
PROOF
<1> TAKE <<m, n>> \in Nat \X Nat
<1> QED

\* WITNESS a tuple literal for an existential goal;
\* its membership is discharged componentwise.
THEOREM \E <<a, b>> \in Nat \X Nat : a + b >= 1
PROOF
<1> WITNESS <<1, 0>> \in Nat \X Nat
<1> QED

\* PICK from an assumed existential, then WITNESS the
\* picked tuple back.
THEOREM ASSUME \E <<a, b>> \in Nat \X Nat : a > 3
  PROVE \E <<c, d>> \in Nat \X Nat : c > 3
PROOF
<1> PICK <<m, n>> \in Nat \X Nat : m > 3
<1> WITNESS <<m, n>> \in Nat \X Nat
<1> QED

\* A finite set of tuples: TAKE records the tuple
\* membership, which splits into the two component
\* alternatives at QED.
THEOREM \A <<a, b>> \in {<<1, 2>>, <<3, 4>>} :
  a + b <= 7
PROOF
<1> TAKE <<a, b>> \in {<<1, 2>>, <<3, 4>>}
<1> QED
====
