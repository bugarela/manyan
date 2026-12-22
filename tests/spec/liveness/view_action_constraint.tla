---- MODULE view_action_constraint ----
\* Under a view the property's action atoms are evaluated on a state's
\* successors generated again: only those the action constraint keeps, as
\* TLC gives liveness only those. Act keeps none, so Fun[y + 1] is never
\* evaluated where y = 3 and the stuttering behaviors violate Prop.
EXTENDS Integers
VARIABLES x, y
Init == x \in 0..2 /\ y = x + 1
Next == x' \in 0..2 /\ y' = (x + y) % 3
Fun == [n \in 1..3 |-> n + x]
Act == x' = 100
V == <<x, y>>
Spec == Init /\ [][Next]_<<x, y>>
Prop == []<><<Fun[y + 1] < 2>>_<<x, y>>
====
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
ACTION_CONSTRAINT Act
PROPERTY Prop
VIEW V
