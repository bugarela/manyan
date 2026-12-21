\* I!Fair is what the configuration puts for N's Fair.
---- MODULE instance_fairness_replaced ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE N
NoFair == WF_x(FALSE)
Spec == I!Init /\ [][I!Next]_x /\ I!Fair
P == <>(x = 2)
====
SPECIFICATION Spec
CONSTANT Fair <- [N] NoFair
PROPERTY P
