\* Element-reading type propagation, discharged by
\* `tla prove`:
\*   swift run tla prove Examples/prove-seq-elements.tla
\*   (exit 0)
\* `Head(s)` reads as the first element (the reading
\* `s[1]` produces, decomposed through Tail/Append/
\* conditional shapes) and `s[i]` as a canonical
\* element variable. A holding `s \in Seq(Nat)`
\* bounds an element reading split on the index being
\* in range, so the bound is only usable under a range
\* premise the proof carries (`Len(s) >= 1`,
\* `i \in 1..Len(s)`): without one the out-of-range
\* reading is unspecified and nothing is claimed. The
\* facts are also library lemmas (`HeadNat`,
\* `TailHeadNat`, `SeqElementNat`), citable as BY
\* facts; a citation is discharged from no context
\* before it may be assumed.
---- MODULE ProveSeqElements ----
EXTENDS Integers, Sequences
VARIABLES queue, received
Init == queue = <<>> /\ received = 0
Enqueue == queue' = Append(queue, 1)
           /\ received' = received
Dequeue == Len(queue) >= 1
           /\ queue' = Tail(queue)
           /\ received' = received + Head(queue)
Next == Enqueue \/ Dequeue
Spec == Init /\ [][Next]_<<queue, received>>
TypeOK == queue \in Seq(Nat)
Nonnegative == received >= 0
Inv == TypeOK /\ Nonnegative

\* The invariant, preserved by append and tail. The
\* consume step is where the element bound lands:
\* the dequeue guard is the range premise that lets
\* the Nat queue's head bound the running total from
\* below.
THEOREM Spec => []Inv
PROOF
<1>1. Init => Inv
  PROOF BY DEF Init, Inv, TypeOK, Nonnegative
<1>2. Inv /\ [Next]_<<queue, received>> => Inv'
  PROOF BY DEF Next, Enqueue, Dequeue, Inv,
               TypeOK, Nonnegative
<1> QED
  PROOF BY <1>1, <1>2

\* Head and indexed readings under their range
\* premises, and a bounded element type.
THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT i,
               s \in Seq(Nat), i \in 1..Len(s)
        PROVE Head(s) \in Nat /\ s[i] \in Nat
PROOF OBVIOUS

THEOREM ASSUME NEW CONSTANT s,
               s \in Seq(1..3), Len(s) >= 2
        PROVE Head(s) >= 1 /\ Head(s) <= 3
              /\ Head(Tail(s)) \in Nat
PROOF OBVIOUS

\* Derived sequences: an append is never empty, so
\* its head needs no length premise.
THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT n,
               s \in Seq(Nat), n \in Nat
        PROVE Head(Append(s, n)) \in Nat
PROOF OBVIOUS

\* The same facts cited as library lemmas.
THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT i,
               s \in Seq(Nat), Len(s) >= 2,
               i \in 1..Len(s)
        PROVE Head(s) \in Nat /\ s[i] \in Nat
              /\ Head(Tail(s)) \in Nat
PROOF BY HeadNat, SeqElementNat, TailHeadNat
====
