---- MODULE DeclInst ----
\* A constant the instance gives as a definition: SANY rejects the module.
EXTENDS Naturals
VARIABLE x
CONSTANT G
INSTANCE InstEarlierN
Init == x = G
Next == x' = x
I2 == x = 2
I7 == x = 7
====
