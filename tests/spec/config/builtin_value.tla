---- MODULE builtin_value ----
\* The configuration's Nat = {0, 1} is Nat's value.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x \in Nat
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTANT Nat = {0, 1}
CHECK_DEADLOCK FALSE
