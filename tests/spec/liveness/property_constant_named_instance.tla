---- MODULE property_constant_named_instance ----
\* (manyan-038) So a definition through an instance without parameters,
\* with its substitutions.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
I == INSTANCE Above WITH C <- 1
Prop == I!N /\ [](x >= 0)
====
SPECIFICATION Spec
PROPERTY Prop
