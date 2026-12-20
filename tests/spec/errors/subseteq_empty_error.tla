---- MODULE subseteq_empty_error ----
\* {} \subseteq S is TRUE whatever S is, but TLC evaluates S.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == {} \subseteq {<<1>>[x + 2]}
====
INIT Init
NEXT Next
INVARIANT Inv
