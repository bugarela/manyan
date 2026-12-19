---- MODULE singleton_function_set_state ----
\* model-checker-hardening manyan-031: a state value [D -> {v}] over a
\* domain TLC cannot enumerate. TLC takes it for finite, as its range has
\* one element, prints it as written where sizing it fails, and reports
\* it cannot fingerprint it (exit 75).
EXTENDS Integers
VARIABLE x
Init == x = [Int -> {3}]
Next == UNCHANGED x
====
INIT Init
NEXT Next
