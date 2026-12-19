---- MODULE OpSteps ----
\* Counter's operator constant Step substituted by a LAMBDA and by an
\* operator's name, as Steps does, but without parameters: proved as written.
EXTENDS Naturals
VARIABLE v
Twice(a, b) == b = 2 * a + 1
I == INSTANCE Counter WITH Step <- LAMBDA a, b : b = a + 1
K == INSTANCE Counter WITH Step <- Twice
Init == v = 0
Next == I!Next \/ K!Next
Inv == v <= 11
====
