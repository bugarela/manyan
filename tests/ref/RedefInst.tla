---- MODULE RedefInst ----
\* G after the instance that gives it: SANY rejects the module.
EXTENDS Naturals
VARIABLE x
INSTANCE InstEarlierN
G == 7
Init == x = G
Next == x' = x
I2 == x = 2
I7 == x = 7
====
