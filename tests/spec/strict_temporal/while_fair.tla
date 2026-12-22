\* options: -strict
\* semantics: TLC cannot handle -+->; hand-derived from Specifying Systems 10.7,
\* to be rechecked with manyan-sem
\* Under fairness a violating prefix is printed with a fair continuation.
---- MODULE while_fair ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x /\ WF_x(x' = (x + 1) % 3)
P == (x = 0 /\ [][x' = x + 1]_x) -+-> (x = 0 /\ [](x < 2))
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
