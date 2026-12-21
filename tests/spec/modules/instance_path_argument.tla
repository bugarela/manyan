---- MODULE instance_path_argument ----
\* As instance_path_incomplete, the path passed as an operator.
EXTENDS TLC
I == INSTANCE N
Ap(F(_)) == F(1)
ASSUME PrintT(Ap(I!Q))
====
