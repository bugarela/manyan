---- MODULE let_of_let ----
\* A LET's definition that reads another is of each state found.
EXTENDS Integers
VARIABLES x, y
Init == LET a == x + 1
            b == a + 1
        IN x \in {1, 2} /\ a > 0 /\ y = b
Next == UNCHANGED <<x, y>>
Inv == y = x + 2
====
INIT Init
NEXT Next
INVARIANT Inv
