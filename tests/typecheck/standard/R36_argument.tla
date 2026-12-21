\* covers: R36
---- MODULE R36_argument ----
EXTENDS Integers
\* @type: ((Int, a) => a, a) => a;
F(G(_, _), x) == G(1, x)
H(i, s) == s
P == F(H, "a") = "b" /\ F(LAMBDA i, j : i + j, 1) = 2
====
