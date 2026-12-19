---- MODULE singleton_function_set_nested ----
\* model-checker-hardening manyan-031: as singleton_function_set_state,
\* the set inside a tuple.
EXTENDS Naturals
VARIABLE x
Init == x = <<[Nat -> {1}]>>
Next == UNCHANGED x
====
INIT Init
NEXT Next
