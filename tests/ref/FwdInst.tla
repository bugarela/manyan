---- MODULE FwdInst ----
VARIABLE y
---- MODULE N ----
CONSTANT c
D == c
====
I == INSTANCE N WITH c <- K
K == 1
Init == y = I!D
Next == y' = y
====
