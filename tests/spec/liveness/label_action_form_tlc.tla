---- MODULE label_action_form_tlc ----
\* As TLC without -strict: TLC rejects the property.
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
Prop == lbl :: (x = 0 /\ [][x' = x]_x)
====
SPECIFICATION Spec
PROPERTY Prop
