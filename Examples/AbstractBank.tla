---- MODULE AbstractBank ----
EXTENDS Integers
VARIABLE balances
vars == <<balances>>
Accounts == {"alice", "bob"}
Init == balances = [a \in Accounts |-> 10]
Transfer(from, to, amount) ==
    /\ from \in Accounts /\ to \in Accounts /\ from /= to
    /\ amount \in 1..3
    /\ balances[from] >= amount
    /\ balances' = [balances EXCEPT ![from] = @ - amount,
                                   ![to] = @ + amount]
Next == \E from, to \in Accounts, amount \in 1..3 :
    Transfer(from, to, amount)
Spec == Init /\ [][Next]_vars
NoOverdraft == \A a \in Accounts : balances[a] >= 0
====
