---- MODULE Forward ----
\* An operator parameter passed on, never applied: W's g is an operator
\* because A2's is.
EXTENDS Naturals
VARIABLE x
Add(a, b) == a + b
A2(g(_, _), b) == g(b, 1)
W(g(_, _), b) == A2(g, b)
Init == x = 0
Next == x < 3 /\ x' = W(Add, x)
Inv == x <= 3
====
