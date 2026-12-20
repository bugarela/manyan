---- MODULE state_property_constant_if ----
\* A state-level property whose value is constant is checked on the
\* initial states, not rejected as constant.
EXTENDS Integers
VARIABLE x
Init == x \in BOOLEAN
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == IF 1 = 1 THEN FALSE ELSE x
====
SPECIFICATION Spec
PROPERTY Prop
