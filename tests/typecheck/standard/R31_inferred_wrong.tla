\* covers: R31
---- MODULE R31_inferred_wrong ----
EXTENDS Integers
Max(S) == CHOOSE x \in S : \A y \in S : y <= x
P == Max({"a"})
====
