\* options: -strict
\* semantics: TLC cannot handle -+->; hand-derived from Specifying Systems 10.7,
\* to be rechecked with manyan-sem
\* No behavior is fair: the property holds of them all.
---- MODULE while_no_behavior ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = 1 - x]_x /\ WF_x(x' = 5)
P == (x = 0) -+-> (x = 1)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
