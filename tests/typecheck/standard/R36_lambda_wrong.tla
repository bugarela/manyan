\* covers: R36
---- MODULE R36_lambda_wrong ----
EXTENDS Integers
F(G(_)) == G(1) = 1
P == F(LAMBDA x : x + "a")
====
