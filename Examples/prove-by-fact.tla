\* Arbitrary expressions as BY facts, discharged by
\* `tla prove`:
\*   swift run tla prove Examples/prove-by-fact.tla  (exit 0)
\* Each BY expression fact is proved from the context
\* before it may be assumed for the goal; a fact that is
\* refuted or undecided keeps the obligation unproven
\* with the fact named, never assumed. A bare name keeps
\* its old meaning (step, theorem, definition, backend),
\* so a definition used as a fact is parenthesised.
---- MODULE ProveByFact ----
EXTENDS Integers
VARIABLE state
Init == state = "running"
Finish == state = "running" /\ state' = "done"
Next == Finish
Spec == Init /\ [][Next]_state
FairSpec == Spec /\ WF_state(Finish)
Running == state = "running" \/ state = "done"

\* The BY fact is the temporal theorem itself, proved by
\* the WF1 obligations with fairness checked against its
\* own antecedent; modus ponens with the assumed FairSpec
\* then closes the bare eventually goal.
THEOREM ASSUME FairSpec PROVE <>(state = "done")
PROOF BY (FairSpec => <>(state = "done"))

\* Facts chain in list order: each may use the ones
\* before it.
THEOREM ASSUME NEW CONSTANT n, n >= 0
        PROVE n + 2 >= 2
PROOF BY n + 1 >= 1, n + 2 >= 2

\* A definition used as a fact is parenthesised; bare
\* `BY Running` would name the definition and assert
\* nothing.
THEOREM ASSUME Running PROVE Running
PROOF BY (Running)
====
