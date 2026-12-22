\* options: -strict
\* semantics: TLC cannot check the property; manyan-sem decides it
\* A TLC-accepted property and one TLC cannot check, together.
---- MODULE two_properties ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == []<>(x = 0)
Q == <><<x' = 0 /\ x = 1>>_x
====
SPECIFICATION Spec
PROPERTY P
PROPERTY Q
CHECK_DEADLOCK FALSE
