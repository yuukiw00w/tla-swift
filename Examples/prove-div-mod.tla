\* Div/mod identities and remainder bounds, discharged by
\* `tla prove`:
\*   swift run tla prove Examples/prove-div-mod.tla
\*   (exit 0)
\* A div/mod pair shares one quotient/remainder pair in
\* the linear fragment -- keyed by dividend, divisor, and
\* flooring vs truncating semantics -- so the identity
\* relates the same two variables however it is written.
\* A variable divisor splits on the signs of dividend and
\* divisor, carrying the remainder range and the
\* quotient's sign and magnitude bound in each case; the
\* zero divisor keeps both values free, as TLA+ leaves
\* them undefined, so no identity proves without a
\* nonzero premise. A product of the quotient with a
\* multiple of the divisor linearises through the
\* identity itself. The identity and bounds are also
\* library lemmas (`DivModIdentity`, `ModBounds`, and
\* kin), citable as BY facts; a citation is discharged
\* from no context before it may be assumed. Note that
\* TLA+ `%` binds no tighter than `+`, so the remainder
\* is parenthesised in the identity.
---- MODULE ProveDivMod ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x

\* A constant divisor: the shared pair closes the
\* identity outright.
THEOREM ASSUME NEW CONSTANT a, a \in Int
        PROVE a = 3 * (a \div 3) + (a % 3)
PROOF OBVIOUS

\* A variable divisor, by the sign split.
THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
               a \in Int, b \in Int, b # 0
        PROVE a = b * (a \div b) + (a % b)
PROOF OBVIOUS

THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
               a \in Int, b \in Int, b > 0
        PROVE a % b >= 0 /\ a % b < b
PROOF OBVIOUS

\* The same facts cited as library lemmas, instantiated
\* at the assumed terms.
THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
               a \in Int, b \in Int, b > 0
        PROVE a = b * (a \div b) + (a % b)
              /\ a % b >= 0 /\ a % b < b
PROOF BY DivModIdentity, ModBounds

\* Naturals, in scope through Integers.
THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
               a \in Nat, b \in Nat, b > 0
        PROVE a \div b \in Nat /\ a % b \in Nat
              /\ a % b < b
PROOF BY NatDivClosed, NatModClosed, NatModLt
====
