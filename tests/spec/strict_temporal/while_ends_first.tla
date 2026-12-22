\* options: -strict
\* semantics: TLC cannot handle -+->; hand-derived from Specifying Systems 10.7,
\* to be rechecked with manyan-sem
\* F fails at x = 1, and G need hold only up to there.
---- MODULE while_ends_first ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
P == [](x < 1) -+-> [][x' = x + 1]_x
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
