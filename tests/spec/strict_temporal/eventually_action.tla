\* options: -strict
\* semantics: TLC cannot check the property; manyan-sem decides it
\* <><<A>>_v alone: the first step changes x.
---- MODULE eventually_action ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == <><<x' # x>>_x
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
