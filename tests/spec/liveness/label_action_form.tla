---- MODULE label_action_form ----
\* options: -strict
\* semantics: TLC rejects the formula; a label does not change it, and it holds (#131)
\* Under a label TLC finds no [][A]_v to split off: an action form it cannot
\* check. Manyan sees through the label when TLC's tableau cannot take it.
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
Prop == lbl :: (x = 0 /\ [][x' = x]_x)
====
SPECIFICATION Spec
PROPERTY Prop
