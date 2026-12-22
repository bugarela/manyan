\* options: -strict
\* semantics: TLC cannot check the property; manyan-sem decides it
\* Each x = 0 is followed by a step to 2.
---- MODULE leadsto_action_holds ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == (x = 0) ~> <><<x' = 2>>_x
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
