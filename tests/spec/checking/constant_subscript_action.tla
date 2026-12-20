---- MODULE constant_subscript_action ----
\* [A]_c and UNCHANGED c of a constant c are TRUE: c' is c.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ [FALSE]_FALSE /\ UNCHANGED 1
Inv == x < 2
====
INIT Init
NEXT Next
INVARIANT Inv
