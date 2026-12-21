\* A THEOREM temporal obligation with a user-supplied
\* intermediate predicate: settlement stages through
\* "Alice is empty", a predicate over a record field the
\* automatic candidates cannot spell. The \* @via
\* annotation above the THEOREM supplies it;
\* `tla prove --via 'balances.alice = 0'` supplies the
\* same hint from the command line and overrides the
\* annotation. Delete the annotation and the theorem
\* stays unproven (exit 3): the theorem engine has no
\* exhaustion fallback. The same staging can be written
\* as structured proof steps instead (Spec => Inv ~>
\* balances.alice = 0, then on to the target, closed by
\* QED BY the two steps).
\*   swift run tla prove Examples/prove-theorem-via.tla
\*   (exit code 0)
---- MODULE ProveTheoremVia ----
EXTENDS Integers
VARIABLE balances
vars == <<balances>>
Init == balances = [alice |-> 2, bob |-> 1]
Settle == IF balances.alice > 0
          THEN balances' =
            [balances EXCEPT !.alice = @ - 1, !.bob = @ + 1]
          ELSE balances.bob > 0
               /\ balances' =
                 [balances EXCEPT !.bob = @ - 1]
Next == Settle
Spec == Init /\ [][Next]_vars /\ WF_vars(Settle)
Inv == balances.alice >= 0 /\ balances.bob >= 0
AliceBalance == balances.alice
BobBalance == balances.bob
\* @via balances.alice = 0
THEOREM Settled ==
  Spec => <>(balances.alice = 0 /\ balances.bob = 0)
====
