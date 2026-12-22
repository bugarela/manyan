\* As TLC: eventually_always_action without -strict.
---- MODULE eventually_always_action_tlc ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == [](x = 0 => <>[][x' # 2]_x)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
