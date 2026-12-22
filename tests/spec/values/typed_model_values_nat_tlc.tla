---- MODULE typed_model_values_nat_tlc ----
\* As TLC: a typed model value sought in Nat is an error.
EXTENDS Naturals
CONSTANT P1
ASSUME P1 \in Nat
====
CONSTANT P1 = p_1
