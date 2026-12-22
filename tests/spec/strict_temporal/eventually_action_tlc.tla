\* TLC cannot check it.
---- MODULE eventually_action_tlc ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == <><<x' # x>>_x
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
