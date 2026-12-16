---- MODULE InstStd ----
\* InstStdN's Len is Sequences', not the Len defined here: the reference
\* cannot name the standard one, so it cannot say what the model is.
EXTENDS Naturals
VARIABLE x
Len(s) == 7
I == INSTANCE InstStdN WITH c <- 1
Init == x = I!F
Next == x' = x
Inv == x = 2
====
