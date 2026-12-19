---- MODULE constant_as_action ----
\* semantics: TLC fails with a ClassCastException on a constant disjunct of the next-state relation
\* A disjunct of Next that is a constant is an action: FALSE allows no step.
EXTENDS Naturals
CONSTANT Flag
VARIABLE x
Init == x = 0
Next == (x < 2 /\ x' = x + 1) \/ Flag
====
INIT Init
NEXT Next
CONSTANT Flag = FALSE
