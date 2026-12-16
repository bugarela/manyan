---- MODULE label_let_property ----
\* TLC splits a property through LET, not through a label: the labeled
\* part is whole, a state predicate the initial state violates.
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
Prop == lbl :: (LET A == x IN FALSE)
====
SPECIFICATION Spec
PROPERTY Prop
