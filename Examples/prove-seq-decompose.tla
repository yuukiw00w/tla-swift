\* Concat/SubSeq head decomposition, discharged by
\* `tla prove`:
\*   swift run tla prove Examples/prove-seq-decompose.tla
\*   (exit 0)
\* A concat or SubSeq reading decomposes as a split on
\* where the index lands: `Head(s \o t)` is `Head(s)`
\* under `Len(s) >= 1` and `Head(t)` under
\* `Len(s) = 0` with `t` nonempty, `(s \o t)[i]` is
\* `s[i]` or `t[i - Len(s)]` on its side of the seam,
\* and `SubSeq(s, m, n)[i]` is `s[m + i - 1]` inside
\* its range (`1 <= m`, `1 <= i`, `i <= n - m + 1`).
\* Out of range the reading is unspecified and stays
\* an abstract variable, so without the range premise
\* nothing is claimed. The facts are also library
\* lemmas (`ConcatHead`, `ConcatHeadEmpty`,
\* `SubSeqHead`),
\* citable as BY facts; a citation is discharged from
\* no context before it may be assumed.
---- MODULE ProveSeqDecompose ----
EXTENDS Integers, Sequences
VARIABLE queue
Init == queue = <<>>
Next == queue' = Append(queue, 1)
Spec == Init /\ [][Next]_queue

\* The head of a concat, from either side of the seam,
\* and its element type when either side may supply it.
THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
               s \in Seq(Int), t \in Seq(Int),
               Len(s) >= 1
        PROVE Head(s \o t) = Head(s)
PROOF OBVIOUS

THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
               s \in Seq(Nat), t \in Seq(Nat),
               Len(s) = 0, Len(t) >= 1
        PROVE Head(s \o t) = Head(t)
              /\ Head(s \o t) \in Nat
PROOF OBVIOUS

THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
               s \in Seq(Nat), t \in Seq(Nat),
               Len(s) + Len(t) >= 1
        PROVE Head(s \o t) \in Nat
PROOF OBVIOUS

\* An indexed concat element, on each side.
THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
               NEW CONSTANT i,
               s \in Seq(Int), t \in Seq(Int),
               i \in 1..Len(s)
        PROVE (s \o t)[i] = s[i]
PROOF OBVIOUS

THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
               NEW CONSTANT i,
               s \in Seq(Int), t \in Seq(Int),
               i > Len(s), i <= Len(s) + Len(t)
        PROVE (s \o t)[i] = t[i - Len(s)]
PROOF OBVIOUS

\* A SubSeq element is the base element inside its
\* range; the Nat bound additionally needs the base
\* index inside the sequence.
THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT m,
               NEW CONSTANT n, NEW CONSTANT i,
               s \in Seq(Int), m \in Int, n \in Int,
               i \in Int, m >= 1, i >= 1,
               i <= n - m + 1
        PROVE SubSeq(s, m, n)[i] = s[m + i - 1]
PROOF OBVIOUS

THEOREM ASSUME NEW CONSTANT s,
               s \in Seq(Nat), Len(s) >= 3
        PROVE Head(SubSeq(s, 2, 3)) = s[2]
              /\ Head(SubSeq(s, 2, 3)) \in Nat
PROOF OBVIOUS

\* The same facts cited as library lemmas.
THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
               NEW CONSTANT m, NEW CONSTANT n,
               s \in Seq(Int), t \in Seq(Int),
               m \in Int, n \in Int,
               Len(s) >= 1, m >= 1, m <= n
        PROVE Head(s \o t) = Head(s)
              /\ Head(SubSeq(s, m, n)) = s[m]
PROOF BY ConcatHead, SubSeqHead
====
