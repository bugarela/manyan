\* options: -strict
\* semantics: TLC cannot check the property; manyan-sem decides it
\* [][A]_v in a disjunction holds by its other part.
---- MODULE box_action_or_eventually ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == ([][x' > x]_x) \/ <>(x = 2)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
