\* As TLC: eventually_action_stutters without -strict.
---- MODULE eventually_action_stutters_tlc ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
P == <><<x' # x>>_x
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
