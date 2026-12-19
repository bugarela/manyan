---- MODULE labeled_box_action_violated ----
\* semantics: TLC rejects a label on [][A]_v, which names the formula and
\* does not change it: the step from 0 to 1 violates it (#131)
\* As labeled_box_action, a property that does not hold.
\* options: -deadlock -strict
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == lbl :: [][x' <= x]_x
====
SPECIFICATION Spec
PROPERTY Prop
