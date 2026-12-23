\* Subset cardinality and natural multiplication closure,
\* discharged by `tla prove`:
\*   swift run tla prove Examples/prove-subset-product.tla
\*   (exit 0)
\* A subset leaf splits on the right side's finiteness:
\* finite, the subset is finite and no larger; infinite,
\* Cardinality is unspecified in FiniteSets, so nothing
\* is claimed without the finiteness premise. A general
\* product splits on the factors' signs (positive, zero,
\* negative), carrying the product's sign and magnitude
\* bounds, which closes natural multiplication and the
\* sign rules while upper bounds on unbounded products
\* stay undecided. Both are also library lemmas
\* (`SubsetCardinalityLe`, `NatMulClosed`, and kin),
\* citable as BY facts; a citation is discharged from no
\* context before it may be assumed.
---- MODULE ProveSubsetProduct ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x

\* A subset of a finite set, outright.
THEOREM ASSUME NEW CONSTANT S, NEW CONSTANT T,
               IsFiniteSet(T), S \subseteq T
        PROVE Cardinality(S) <= Cardinality(T)
              /\ IsFiniteSet(S)
PROOF OBVIOUS

\* The same facts cited as library lemmas, instantiated
\* at the assumed sets.
THEOREM ASSUME NEW CONSTANT S, NEW CONSTANT T,
               IsFiniteSet(T), S \subseteq T
        PROVE Cardinality(S) <= Cardinality(T)
              /\ IsFiniteSet(S)
PROOF BY SubsetCardinalityLe, SubsetFinite

\* Naturals multiply to a natural, outright and cited.
THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
               a \in Nat, b \in Nat
        PROVE a * b \in Nat
PROOF OBVIOUS

THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
               a \in Nat, b \in Nat
        PROVE a * b \in Nat /\ a * b >= 0
PROOF BY NatMulClosed, MulNonnegative

\* The sign rules and magnitude bounds of the split.
THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
               a >= 1, b <= 0 - 1
        PROVE a * b <= 0 - 1 /\ a * b <= b
PROOF OBVIOUS
====
