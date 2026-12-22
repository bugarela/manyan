\* options: -strict
\* semantics: TLC cannot check the property; manyan-sem decides it
\* An action on the right of ~>, violated: x never steps from 2 to 2.
---- MODULE leadsto_action ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == (x = 1) ~> <><<x' = x>>_x
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
