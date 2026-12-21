\* covers: R31
---- MODULE R31_inferred ----
EXTENDS Integers, Sequences
Max(S) == CHOOSE x \in S : \A y \in S : y <= x
F(s, i) == Append(s, i + 1)
P == Max({1, 2}) = F(<<>>, 1)[1]
====
