---- MODULE bounds_empty_first_invariant_tlc ----
\* As TLC without -strict: an invariant evaluates every bound's set
\* before it binds any, so the second set's error is reported though the
\* first is empty.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == \A a \in {}, b \in <<1, 2>>[x + 3] : FALSE
====
INIT Init
NEXT Next
INVARIANT Inv
