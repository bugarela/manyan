\* covers: R36
\* semantics: Apalache takes a LAMBDA in another for a recursive use of it
---- MODULE R36_lambda_in_lambda ----
F(G(_, _), x) == G(x, x)
H(G(_), x) == G(x)
P == F(LAMBDA x, y : H(LAMBDA z : x, "a"), 1)
====
