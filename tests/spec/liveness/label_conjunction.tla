---- MODULE label_conjunction ----
\* A labeled conjunction is one part, as TLC splits none under a label.
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
Prop == lbl :: (x = 0 /\ FALSE)
====
SPECIFICATION Spec
PROPERTY Prop
