---- MODULE property_operator_false ----
\* A property that applies an operator whose body is FALSE: TLC splits the
\* property through the call, so the spec is trivially false.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Never(v) == FALSE
Prop == [](x >= 0) /\ Never(x)
====
SPECIFICATION Spec
PROPERTY Prop
