\* options: -strict
\* semantics: TLC cannot check the property; manyan-sem decides it
\* Without fairness x may stay as it is for ever.
---- MODULE eventually_action_stutters ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
P == <><<x' # x>>_x
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
