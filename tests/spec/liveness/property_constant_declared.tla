---- MODULE property_constant_declared ----
\* (manyan-038) So a declared constant, here as the argument of a call.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
CONSTANT C
P(a) == [](x >= 0) /\ a
Prop == P(C)
====
SPECIFICATION Spec
PROPERTY Prop
CONSTANT C = FALSE
