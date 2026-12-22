\* options: -strict
\* semantics: TLC cannot check the property; hand-derived, to be rechecked with manyan-sem
\* An action that prints: TLC's graphs, built by states alone, are not
\* built of it, and the check reaches the step that violates it.
---- MODULE printing_box_action ----
EXTENDS Naturals, TLC
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 5]_x
P == (x = 0) => [][PrintT(x) /\ x' # 0]_x
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
