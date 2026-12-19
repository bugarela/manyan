---- MODULE property_recursive_box_action_tlc ----
\* As TLC without -strict: TLC rejects the property.
\* options: -deadlock
VARIABLE x, y
vars == <<x, y>>
x0 == <<x>>
RECURSIVE x1(_)
x1(d) == IF d THEN [][x']_x0 ELSE x1(~d)
Prop == x1(FALSE)
Init == (x = TRUE) /\ (y = TRUE)
Next == (x' = ~x) /\ (y' = x)
Spec == Init /\ [][Next]_vars
====
SPECIFICATION Spec
PROPERTY Prop
