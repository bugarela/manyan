\* options: -strict
\* semantics: TLC cannot handle -+->; hand-derived from Specifying Systems 10.7,
\* to be rechecked with manyan-sem
\* F with fairness is not the safety form: TLC's error.
---- MODULE while_unsafe_form ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
P == (WF_x(x' = 0)) -+-> (x = 0)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
