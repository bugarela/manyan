\* A fairness condition the configuration makes TRUE is none.
---- MODULE value_of_fairness ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Fair == WF_x(Next)
Spec == Init /\ [][Next]_x /\ Fair
P == <>(x = 3)
====
CONSTANT Fair = TRUE
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
