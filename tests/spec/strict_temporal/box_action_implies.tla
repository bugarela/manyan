\* options: -strict
\* semantics: TLC cannot check the property; manyan-sem decides it
\* [][A]_v under =>: the step 2 -> 0 breaks x' > x.
---- MODULE box_action_implies ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == (x = 0) => [][x' > x]_x
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
