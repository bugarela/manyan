---- MODULE enabled_unchanged_expression_tlc ----
\* As TLC without -strict: in ENABLED, UNCHANGED (x + 1) reads x' before any
\* conjunct assigns it, and fails.
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = IF ENABLED UNCHANGED (x + 1) THEN (x + 1) % 3 ELSE x
Inv == /\ ENABLED UNCHANGED (x + 1)
       /\ ENABLED UNCHANGED <<x>>[1]
       /\ ENABLED UNCHANGED (IF TRUE THEN x ELSE x)
       /\ ENABLED (UNCHANGED (x + 1) /\ x' = x)
       /\ ENABLED (x' = x /\ UNCHANGED (x + 1))
       \* x % 2 is kept by x' = x + 2 too: the conjunct after decides
       /\ ENABLED (UNCHANGED (x % 2) /\ x' = x + 2)
       /\ ~ENABLED (UNCHANGED (x + 1) /\ x' = x + 2)
====
INIT Init
NEXT Next
INVARIANT Inv
