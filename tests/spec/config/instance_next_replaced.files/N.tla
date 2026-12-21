---- MODULE N ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x < 3 /\ x' = x + 1) \/ (x = 3 /\ x' = 0)
Fair == WF_x(Next)
Live == <>(x = 2)
Spec == Init /\ [][Next]_x /\ Fair
====
