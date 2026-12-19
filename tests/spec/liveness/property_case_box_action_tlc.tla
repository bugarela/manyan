---- MODULE property_case_box_action_tlc ----
\* As TLC without -strict: TLC rejects the property.
\* options: -deadlock
EXTENDS Naturals
VARIABLE x, y
vars == <<x, y>>
x0 == <<x>>
N == 2
Prop == CASE FALSE -> []TRUE
          [] N > 1 -> [][x']_x0
          [] OTHER -> <>FALSE
Init == (x = TRUE) /\ (y = TRUE)
Next == (x' = ~x) /\ (y' = x)
Spec == Init /\ [][Next]_vars
====
SPECIFICATION Spec
PROPERTY Prop
