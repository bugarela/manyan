\* options: -strict
\* semantics: TLC cannot check the property; hand-derived, to be rechecked with manyan-sem
\* No state satisfies F: the search does not stop at a finite
\* counterexample of the property, and reports the invariant.
---- MODULE while_false_assumption_invariant ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
P == (x = 0 /\ x = 1) -+-> (x = 5)
I == x < 2
====
SPECIFICATION Spec
PROPERTY P
INVARIANT I
CHECK_DEADLOCK FALSE
