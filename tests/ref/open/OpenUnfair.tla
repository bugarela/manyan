---- MODULE OpenUnfair ----
\* Fairness of no action of Next's: the states with x = 1 are on no fair
\* behavior (the step to 2 stays enabled and Next never takes it), so the
\* prefix that refutes P is no behavior's.  Not violated.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in {1, 2}
        \/ x = 2 /\ x' = 2
Spec == Init /\ [][Next]_x /\ WF_x(x \in {0, 1} /\ x' = x + 1)
P == [](x < 9) -+-> [](x # 1)
====
