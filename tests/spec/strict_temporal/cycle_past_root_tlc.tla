\* As TLC: cycle_past_root without -strict.
---- MODULE cycle_past_root_tlc ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x' = 3 - x
Spec == Init /\ [][Next]_x
P == <>(([][x' = 3]_x) /\ (x = x))
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
