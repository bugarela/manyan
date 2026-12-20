---- MODULE spec_true_literal ----
\* options: -strict
\* semantics: an initial predicate TRUE holds of the one state of no variables, which TLC drops
\* TRUE written as a conjunct of a specification: the empty state.
EXTENDS TLC
Next == Print("next", TRUE)
Spec == TRUE /\ [][Next]_<<>>
====
SPECIFICATION Spec
