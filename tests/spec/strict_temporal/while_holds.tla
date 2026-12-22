\* options: -strict
\* semantics: TLC cannot handle -+->; hand-derived from Specifying Systems 10.7,
\* to be rechecked with manyan-sem
\* Where F holds, G does, and at the next state too.
---- MODULE while_holds ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
P == (x = 0) -+-> (x = 0)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
