---- MODULE labeled_box_action ----
\* semantics: TLC rejects a label on [][A]_v, which names the formula and
\* does not change it: the property holds (#131)
\* (tlc-013) A label directly on [][A]_v: TLC does not take it as an action
\* property and rejects the formula. Manyan sees through it when TLC's
\* tableau cannot take the formula.
\* options: -deadlock -strict
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == lbl :: [][x' >= x]_x
====
SPECIFICATION Spec
PROPERTY Prop
