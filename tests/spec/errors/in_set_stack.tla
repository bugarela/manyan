---- MODULE in_set_stack ----
\* x \in {a, b} and x \in S \cup T: TLC evaluates the set, so its call
\* stack holds the set's and the union's frames.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x \in {x, <<1>>[x + 2]} \cup {}
====
INIT Init
NEXT Next
INVARIANT Inv
