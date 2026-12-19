---- MODULE OpParams ----
\* Counter's operator constant Step substituted in instances with a
\* parameter, by a LAMBDA that reads it and by a definition: proved as written.
EXTENDS Naturals
VARIABLE v
Twice(a, b) == b = 2 * a + 1
I(d) == INSTANCE Counter WITH Step <- LAMBDA a, b : b = a + d
K(d) == INSTANCE Counter WITH Step <- Twice
Init == v = 0
Next == I(1)!Next \/ K(2)!Next
Inv == v <= 7
====
