---- MODULE property_if_box_action_tlc ----
\* As TLC without -strict: TLC rejects the property.
\* options: -deadlock
VARIABLE x, y
vars == <<x, y>>
x0 == <<x>>
Prop == IF FALSE THEN []TRUE ELSE [][x']_x0
Init == (x = TRUE) /\ (y = TRUE)
Next == (x' = ~x) /\ (y' = x)
Spec == Init /\ [][Next]_vars
====
SPECIFICATION Spec
PROPERTY Prop
