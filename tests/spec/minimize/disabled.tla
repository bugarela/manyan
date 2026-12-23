\* options: -minimize
\* semantics: -minimize prints a shortest counterexample, not TLC's
\* WF holds because its action is disabled in a state of the loop, or taken.
---- MODULE disabled ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Up == x < 2 /\ x' = x + 1
Down == x > 0 /\ x' = x - 1
Next == Up \/ Down
Spec == Init /\ [][Next]_x /\ WF_x(Up)
P == <>(x = 2)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
