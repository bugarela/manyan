\* options: -strict
\* semantics: TLC cannot handle -+->; hand-derived from Specifying Systems 10.7,
\* to be rechecked with manyan-sem
\* The empty prefix satisfies x = 0, so G must hold in the first state: it does not.
---- MODULE while_initial ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
P == (x = 0) -+-> (x = 1)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
