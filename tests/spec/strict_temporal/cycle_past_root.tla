\* options: -strict
\* semantics: TLC cannot check the property; manyan-sem decides it
\* The counterexample's cycle: the node it starts at already holds the
\* action that keeps x from stuttering, so it must take a step.
---- MODULE cycle_past_root ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x' = 3 - x
Spec == Init /\ [][Next]_x
P == <>(([][x' = 3]_x) /\ (x = x))
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
