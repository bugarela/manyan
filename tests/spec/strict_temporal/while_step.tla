\* options: -strict
\* semantics: TLC cannot handle -+->; hand-derived from Specifying Systems 10.7,
\* to be rechecked with manyan-sem
\* The step 2 -> 0 breaks both, after three states that hold F: G fails one
\* state longer than F, violating it.
---- MODULE while_step ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
P == (x = 0 /\ [][x' = x + 1]_x) -+-> (x = 0 /\ [][x' = x + 1]_x)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
