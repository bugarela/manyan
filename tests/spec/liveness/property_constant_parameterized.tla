---- MODULE property_constant_parameterized ----
\* A definition through an instance with parameters is no value to TLC: the
\* property is violated.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
I(C) == INSTANCE Above
Prop == I(1)!N /\ [](x >= 0)
====
SPECIFICATION Spec
PROPERTY Prop
