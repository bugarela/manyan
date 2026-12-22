\* options: -strict
\* semantics: TLC cannot check the property; manyan-sem decides it
\* <> of [][A]_v nested under []: x = 1 recurs, so no suffix is free of the step.
---- MODULE eventually_always_action ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == [](x = 0 => <>[][x' # 2]_x)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
