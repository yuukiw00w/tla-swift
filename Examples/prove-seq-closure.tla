\* Sequence membership closure, discharged by
\* `tla prove`:
\*   swift run tla prove Examples/prove-seq-closure.tla
\*   (exit 0)
\* A `s \in Seq(S)` leaf is an abstract proposition
\* keyed by the sequence and element-set expressions.
\* A negated closure shape splits over the premises
\* that would close it (Append/Tail/concat/SubSeq and
\* an element update preserve the element type), a
\* holding tuple bounds each element, and a holding
\* membership widens along Nat <= Int. The converse
\* is not claimed: Append(s, n) \in Seq(Int) does not
\* prove s \in Seq(Int), because Len of a non-sequence
\* is unspecified. The closure facts are also library
\* lemmas (`AppendSeq`, `TailSeq`, and kin), citable
\* as BY facts; a citation is discharged from no
\* context before it may be assumed.
---- MODULE ProveSeqClosure ----
EXTENDS Integers, Sequences
VARIABLE queue
Init == queue = <<>>
Next == queue' = Append(queue, 1) \/ queue' = Tail(queue)
Spec == Init /\ [][Next]_queue
TypeOK == queue \in Seq(Int)

\* The TypeOK invariant, preserved by append and tail.
THEOREM Spec => []TypeOK
PROOF
<1>1. Init => TypeOK
  PROOF BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_queue => TypeOK'
  PROOF BY DEF Next, TypeOK
<1> QED
  PROOF BY <1>1, <1>2

\* Closure outright: append, tail, concat, SubSeq, an
\* element update, and the empty tuple.
THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
               NEW CONSTANT n,
               s \in Seq(Int), t \in Seq(Int), n \in Int
        PROVE Append(s, n) \in Seq(Int)
              /\ Tail(s) \in Seq(Int)
              /\ s \o t \in Seq(Int)
              /\ SubSeq(s, 1, n) \in Seq(Int)
              /\ [s EXCEPT ![1] = n] \in Seq(Int)
              /\ <<>> \in Seq(Int)
PROOF OBVIOUS

\* The element type is preserved and widens: a Nat
\* sequence stays Nat under append and tail, and is
\* an Int sequence.
THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT n,
               s \in Seq(Nat), n \in Nat
        PROVE Append(s, n) \in Seq(Nat)
              /\ Tail(s) \in Seq(Int)
              /\ s \in Seq(Int)
PROOF OBVIOUS

\* The same facts cited as library lemmas.
THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT n,
               s \in Seq(Int), n \in Int
        PROVE Append(s, n) \in Seq(Int)
              /\ Tail(s) \in Seq(Int)
PROOF BY AppendSeq, TailSeq
====
