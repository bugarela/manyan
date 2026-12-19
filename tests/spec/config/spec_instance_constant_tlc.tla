---- MODULE spec_instance_constant_tlc ----
\* As TLC without -strict.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
I == INSTANCE Formula WITH c <- WF_x(Next)
Spec == Init /\ [][Next]_x /\ I!D
Live == []<>(x = 1)
====
SPECIFICATION Spec
PROPERTY Live
