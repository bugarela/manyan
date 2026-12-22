\* As TLC: box_action_or_eventually without -strict.
---- MODULE box_action_or_eventually_tlc ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == ([][x' > x]_x) \/ <>(x = 2)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
