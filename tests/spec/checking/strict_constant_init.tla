---- MODULE strict_constant_init ----
\* semantics: with no variables, Init == TRUE holds of the one state and
\* Next == FALSE leaves it no step: a deadlock (Specular D-33). TLC
\* refuses a constant initial predicate.
\* options: -strict
Init == TRUE
Next == FALSE
====
INIT Init
NEXT Next
