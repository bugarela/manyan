---- MODULE InstEarlier ----
\* G here is before the instance that gives it again: SANY keeps this one.
EXTENDS Naturals
VARIABLE x
G == 7
INSTANCE InstEarlierN
Init == x = G
Next == x' = x
I2 == x = 2
I7 == x = 7
====
