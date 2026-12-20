---- MODULE spec_true_literal_tlc ----
\* TRUE written as a conjunct of a specification is dropped, as a
\* constant definition is: with no variables, no initial state.
EXTENDS TLC
Next == Print("next", TRUE)
Spec == TRUE /\ [][Next]_<<>>
====
SPECIFICATION Spec
