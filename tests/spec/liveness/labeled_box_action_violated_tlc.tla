---- MODULE labeled_box_action_violated_tlc ----
\* As TLC without -strict: TLC rejects the property.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == lbl :: [][x' <= x]_x
====
SPECIFICATION Spec
PROPERTY Prop
