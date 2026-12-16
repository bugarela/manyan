---- MODULE InstVar ----
EXTENDS Naturals
VARIABLE v
INSTANCE InstVarN
Init == v = 0
Next == Inc /\ v < 3
Inv == Small
Low == v < 3
====
