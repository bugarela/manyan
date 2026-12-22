---- MODULE typed_model_values_apply_tlc ----
\* As TLC: a function of numbers applied to a typed model value compares
\* each key with it, an error.
CONSTANT P1
f == [i \in {1, 2} |-> i]
ASSUME f[P1] = 1
====
CONSTANT P1 = p_1
