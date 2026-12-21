---- MODULE fcn_argument_subexpression ----
\* f[a, b] is f[<<a, b>>]: its second part is the tuple, as SANY.
EXTENDS Integers, TLC
f == [a \in 1..2, b \in 1..3 |-> a + b]
D(k) == f[k, k + 1]
L(k) == LET j == k + 1 IN f[k, j]
ASSUME PrintT(<<D(1)!2, D(2)!>>, D(1)!2!1, D(1)!2!>>, D(1)!1[2, 2]>>)
ASSUME PrintT(<<L(1)!:!j, L(1)!1!2>>)
====
