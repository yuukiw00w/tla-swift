\* Library lemmas cited as BY/USE facts, discharged by
\* `tla prove`:
\*   swift run tla prove Examples/prove-library-lemmas.tla
\*   (exit 0)
\* A lemma is in scope only when its module is
\* EXTENDS-ed (Integers, Sequences, and FiniteSets each
\* bring Naturals). The citation is not trusted: the
\* lemma's statement is discharged from no context
\* before it may be assumed, and a cited universal
\* lemma is instantiated at the terms the context gives
\* memberships for. The full registry is in
\* docs/modeling.md; a proved theorem or a definition
\* of the same name in the module wins over the library.
---- MODULE ProveLibraryLemmas ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE queue
Init == queue = <<>>
Next == queue' = Append(queue, 1)
Spec == Init /\ [][Next]_queue

\* Sequences: the append length, instantiated at the
\* assumed sequence and element.
THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT n,
               s \in Seq(Int), n \in Int
        PROVE Len(Append(s, n)) = Len(s) + 1
PROOF BY AppendLen

\* Naturals, in scope through Integers: a natural is
\* an integer, and naturals add to a natural.
THEOREM ASSUME NEW CONSTANT m, m \in Nat
        PROVE m \in Int /\ m + m \in Nat
PROOF BY NatSubsetInt, NatAddClosed

\* FiniteSets: cardinality of a finite set is a
\* natural, and a union of finite sets is finite. The
\* unbounded set binders instantiate at the names the
\* goal and assumptions read.
THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
               IsFiniteSet(a), IsFiniteSet(b)
        PROVE Cardinality(a) \in Nat
              /\ IsFiniteSet(a \cup b)
PROOF BY CardinalityInNat, UnionFinite

\* USE brings a lemma in for the rest of the proof
\* sequence; HIDE takes it out again, and an explicit
\* BY citation brings it back for that leaf.
THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
               s \in Seq(Int), t \in Seq(Int)
        PROVE Len(s \o t) = Len(s) + Len(t)
PROOF
<1> USE ConcatLen
<1> QED

THEOREM ASSUME NEW CONSTANT s, s \in Seq(Int)
        PROVE Len(s) \in Nat
PROOF
<1> USE LenInNat
<1> HIDE LenInNat
<1> QED PROOF BY Sequences!LenInNat
====
