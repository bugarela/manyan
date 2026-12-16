---- MODULE SubstOpen ----
EXTENDS Naturals
CONSTANT F(_)
VARIABLE x
FVal(a) == a + 1
Init == x = 0
Next == x < 3 /\ x' = F(x)
Inv == x \in 0..3
====
