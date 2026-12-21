---- MODULE lazy_let_init ----
\* A function or filter a LET names is read in the state found, not the one it was first read in.
EXTENDS Integers
VARIABLES x, y, z
Init == LET g == [n \in 1..3 |-> n + x]
            h == <<g, 7>>
            s == {n \in Nat : n > x}
        IN x \in {1, 2} /\ y = <<g[3], h[1][3]>> /\ z = (2 \in s)
Next == UNCHANGED <<x, y, z>>
Inv == y = <<x + 3, x + 3>> /\ z = (x = 1)
====
INIT Init
NEXT Next
INVARIANT Inv
