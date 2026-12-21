\* Temporal THEOREM proof: a fair job finishes. `tla prove`
\* discharges Spec => <>Done and Spec => (Running ~> Done)
\* by WF1 obligations chained through the intermediate
\* predicate status = "running", under the fairness
\* conjuncts the antecedent assumes. Drop the WF conjuncts
\* from Spec and both theorems stay unproven (exit 3):
\* stuttering forever is a legal behavior.
\*   swift run tla prove Examples/prove-temporal.tla   (exit 0)
---- MODULE ProveTemporal ----
VARIABLE status
Init == status = "queued"
Start == status = "queued" /\ status' = "running"
Finish == status = "running" /\ status' = "done"
Next == Start \/ Finish
Spec == Init /\ [][Next]_status
        /\ WF_status(Start) /\ WF_status(Finish)
Done == status = "done"
Running == status = "running"
THEOREM Finishes == Spec => <>Done
THEOREM RunningLeadsToDone == Spec => (Running ~> Done)
====
