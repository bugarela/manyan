---- MODULE in_setenum_stack ----
\* As in_set_stack, of x \notin {a, b}.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x \notin {5, <<1>>[x + 2]}
====
INIT Init
NEXT Next
INVARIANT Inv
