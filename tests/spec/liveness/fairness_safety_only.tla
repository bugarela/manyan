---- MODULE fairness_safety_only ----
\* A property with no temporal part: the specification's fairness, which
\* would fail to evaluate, is never evaluated.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(<<TRUE, FALSE>>[x] /\ x' = x + 1)
Prop == x >= 0
Act == [][x' > x]_x
====
SPECIFICATION Spec
PROPERTY Prop
PROPERTY Act
