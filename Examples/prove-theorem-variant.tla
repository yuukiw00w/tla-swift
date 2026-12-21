\* A THEOREM temporal obligation with a user-supplied
\* ranking: the drain needs the weighted variant 3*a + b,
\* because no single variable decreases on every Tick
\* (a Tick with b = 0 moves one unit from a into two of b).
\* The \* @variant annotation above the THEOREM supplies
\* it; `tla prove --variant '3 * a + b'` supplies the same
\* hint from the command line and overrides the
\* annotation. Delete the annotation and the theorem
\* stays unproven (exit 3): the theorem engine has no
\* exhaustion fallback.
\*   swift run tla prove Examples/prove-theorem-variant.tla
\*   (exit code 0)
---- MODULE ProveTheoremVariant ----
EXTENDS Integers
VARIABLES a, b
vars == <<a, b>>
Init == a = 3 /\ b = 0
Tick == a + b > 0
        /\ a' = a - (IF b = 0 THEN 1 ELSE 0)
        /\ b' = b + (IF b = 0 THEN 2 ELSE -1)
Next == Tick
Spec == Init /\ [][Next]_vars /\ WF_vars(Tick)
Inv == a >= 0 /\ b >= 0
\* @variant 3 * a + b
THEOREM Drained == Spec => <>(a = 0 /\ b = 0)
====
