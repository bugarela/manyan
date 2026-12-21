---- MODULE instance_path_incomplete ----
\* A path that ends at an INSTANCE names no operator.
EXTENDS TLC
I == INSTANCE N
Ap(F(_)) == F(1)
ASSUME PrintT(<<I!J!V, I!Q(1)!V>>)
ASSUME PrintT(I!J)
ASSUME PrintT(I!Q(1))
ASSUME PrintT(I!J(1))
ASSUME PrintT(I!Q)
ASSUME PrintT(Ap(I!Q))
====
