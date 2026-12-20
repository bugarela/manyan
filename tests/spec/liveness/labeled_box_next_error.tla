---- MODULE labeled_box_next_error ----
\* A label on []P makes it a temporal property, not an invariant: TLC
\* expands the initial state, which violates P, and stops first on the
\* error in its successor.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = CASE x = 1 -> 1
Spec == Init /\ [][Next]_x
Prop == L :: [](x = 1)
====
SPECIFICATION Spec
PROPERTY Prop
