---- MODULE R65_local_lambda_A ----
F(G(_), x) == G(x)
LOCAL R(x) == F(LAMBDA y : y, x)
Q == R(1)
====
