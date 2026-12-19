---- MODULE property_instance_constant_tlc ----
\* As TLC without -strict.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
I == INSTANCE Formula WITH c <- x \in 0..2
P == I!D
====
SPECIFICATION Spec
PROPERTY P
