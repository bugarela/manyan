---- MODULE property_constant_conjunct ----
\* (manyan-038) A conjunct that an operator defines as a constant FALSE is
\* its value to TLC: the spec is trivially false before the search, though
\* an earlier conjunct and an invariant fail.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Never == 1 < 1
Prop == (x = 1) /\ (Never /\ [](x >= 0))
Inv == x < 0
====
SPECIFICATION Spec
PROPERTY Prop
INVARIANT Inv
