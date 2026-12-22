\* As TLC: leadsto_action_holds without -strict.
---- MODULE leadsto_action_holds_tlc ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == (x = 0) ~> <><<x' = 2>>_x
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
