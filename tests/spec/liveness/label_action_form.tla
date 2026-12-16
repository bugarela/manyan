---- MODULE label_action_form ----
\* Under a label TLC finds no [][A]_v to split off: an action form it cannot check.
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
Prop == lbl :: (x = 0 /\ [][x' = x]_x)
====
SPECIFICATION Spec
PROPERTY Prop
