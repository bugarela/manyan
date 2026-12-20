---- MODULE OpNestN ----
\* Counter's operator constant Step substituted by Twice, defined before
\* the instance: for OpNest to instantiate.
EXTENDS Naturals
VARIABLE v
Twice(a, b) == b = 2 * a + 1
I == INSTANCE Counter WITH Step <- Twice
Next == I!Next
====
