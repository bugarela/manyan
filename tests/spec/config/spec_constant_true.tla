---- MODULE spec_constant_true ----
\* options: -strict
\* semantics: an initial predicate TRUE holds of the one state of no variables, which TLC drops
\* Init, a constant TRUE, has the empty state; Next steps from it.
EXTENDS TLC
Init == TRUE
Next == Print("next", TRUE)
Spec == Init /\ [][Next]_<<>>
====
SPECIFICATION Spec
