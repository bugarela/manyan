---- MODULE InstConst ----
\* A definition of an instance the configuration sets: Max = [InstConstLib] 3.
EXTENDS Naturals
VARIABLE x
I == INSTANCE InstConstLib
Init == x = 0
Next == x < I!Max /\ x' = x + 1
Small == x < I!Max
====
