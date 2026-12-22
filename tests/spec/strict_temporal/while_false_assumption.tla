\* options: -strict
\* semantics: TLC cannot handle -+->; hand-derived from Specifying Systems 10.7,
\* to be rechecked with manyan-sem
\* No state satisfies F: whether F is satisfiable is not known,
\* where the book says the property holds.
---- MODULE while_false_assumption ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
P == (x = 0 /\ x = 1) -+-> (x = 5)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
