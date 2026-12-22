\* As TLC: two_properties without -strict.
---- MODULE two_properties_tlc ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == []<>(x = 0)
Q == <><<x' = 0 /\ x = 1>>_x
====
SPECIFICATION Spec
PROPERTY P
PROPERTY Q
CHECK_DEADLOCK FALSE
