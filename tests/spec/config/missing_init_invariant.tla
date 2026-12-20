---- MODULE missing_init_invariant ----
\* options: -strict
\* semantics: an initial predicate TRUE holds of the one state of no variables, which TLC drops
\* The invariant is checked in the empty state, and its step to itself.
EXTENDS Naturals
Init == TRUE
Next == TRUE
Spec == Init /\ [][Next]_<<>>
Inv == 1 + 1 = 2
====
SPECIFICATION Spec
INVARIANT Inv
