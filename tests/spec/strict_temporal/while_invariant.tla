\* options: -strict
\* semantics: TLC cannot handle -+->; hand-derived from Specifying Systems 10.7,
\* to be rechecked with manyan-sem
\* G fails at x = 2, F holding before.
---- MODULE while_invariant ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
P == (x = 0 /\ [][x' = x + 1]_x) -+-> (x = 0 /\ [](x < 2))
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
