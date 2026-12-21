---- MODULE lazy_let_step ----
\* A function or filter a LET or an argument holds, read primed and then unprimed.
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
D(g) == g[1]' - g[1]
Next == x < 3 /\ x' = x + 1 /\ y' = D([n \in 1..3 |-> n + x])
Inv == x = 0 \/ y = 1
Finite == [][LET g == [n \in 1..3 |-> n + x] IN g[1]' = g[1] + 1]_x
Infinite == [][LET g == [n \in Nat |-> n + x] IN g[1]' = g[1] + 1]_x
Argument == [][D([n \in 1..3 |-> n + x]) = 1]_x
Filter == [][LET s == {n \in Nat : n > x} IN x' \notin s' /\ x' \in s]_x
Outer(p) == LET h == p IN LET g == [n \in 1..3 |-> n + h] IN g[1]' = g[1] + 1
Nested == [][Outer(x)]_x
====
INIT Init
NEXT Next
INVARIANT Inv
PROPERTIES Finite Infinite Argument Filter Nested
CHECK_DEADLOCK FALSE
