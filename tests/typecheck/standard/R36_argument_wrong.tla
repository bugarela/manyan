\* covers: R36
---- MODULE R36_argument_wrong ----
EXTENDS Integers
\* @type: ((Int, a) => a, a) => a;
F(G(_, _), x) == G(1, x)
P == F(LAMBDA i, j : i + j, "a") = "b"
====
