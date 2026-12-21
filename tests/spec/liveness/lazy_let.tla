---- MODULE lazy_let ----
\* A LET's function read primed and then unprimed in a fair step.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == []<><<LET g == [n \in 1..3 |-> n + x] IN g[1]' = g[1] + 1>>_x
====
SPECIFICATION Spec
PROPERTY Prop
