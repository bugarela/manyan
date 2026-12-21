\* I!Next is what the configuration puts for N's Next.
---- MODULE instance_next_replaced ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE N
Next2 == x < 6 /\ x' = x + 1
Spec == I!Init /\ [][I!Next]_x
P == [](x < 5)
====
SPECIFICATION Spec
CONSTANT Next <- [N] Next2
PROPERTY P
CHECK_DEADLOCK FALSE
