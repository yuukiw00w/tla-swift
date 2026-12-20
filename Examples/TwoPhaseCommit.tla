---- MODULE TwoPhaseCommit ----
\* Two-phase commit, reduced: resource managers prepare, then the
\* transaction manager commits once every manager is prepared, or
\* aborts while it is still in its initial state. A hand-written
\* spec in the shape of the tlaplus/Examples original, checked with
\* the .cfg beside it:
\*   swift run tla Examples/TwoPhaseCommit.tla   (exit code 0)
EXTENDS Integers, FiniteSets

CONSTANTS RM

VARIABLES rmState, tmState, tmPrepared

vars == <<rmState, tmState, tmPrepared>>

Init ==
    /\ rmState = [r \in RM |-> "working"]
    /\ tmState = "init"
    /\ tmPrepared = {}

Prepare(r) ==
    /\ tmState = "init"
    /\ rmState[r] = "working"
    /\ rmState' = [rmState EXCEPT ![r] = "prepared"]
    /\ tmPrepared' = tmPrepared \cup {r}
    /\ UNCHANGED tmState

Commit ==
    /\ tmState = "init"
    /\ tmPrepared = RM
    /\ tmState' = "committed"
    /\ UNCHANGED <<rmState, tmPrepared>>

Abort ==
    /\ tmState = "init"
    /\ tmState' = "aborted"
    /\ rmState' = [r \in RM |-> "aborted"]
    /\ UNCHANGED tmPrepared

Next ==
    \/ \E r \in RM : Prepare(r)
    \/ Commit
    \/ Abort

Spec == /\ Init
        /\ [][Next]_vars
        /\ WF_vars(Commit)

TypeOK ==
    /\ rmState \in [RM -> {"working", "prepared", "aborted"}]
    /\ tmState \in {"init", "committed", "aborted"}
    /\ tmPrepared \subseteq RM

Consistent ==
    tmState = "committed" =>
        \A r \in RM : rmState[r] = "prepared"

====
