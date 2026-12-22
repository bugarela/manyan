---- MODULE property_constant_value ----
\* (manyan-038) A conjunct that an operator defines as a constant other than
\* TRUE or FALSE cannot be used as a property.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Five == 2 + 3
Prop == [](x >= 0) /\ Five
====
SPECIFICATION Spec
PROPERTY Prop
