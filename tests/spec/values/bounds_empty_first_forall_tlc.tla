---- MODULE bounds_empty_first_forall_tlc ----
\* As TLC without -strict: each bound's set is evaluated before any binds,
\* so the second set's error is reported though the first is empty.
EXTENDS Naturals
VARIABLE x
Init == x = 0 /\ \A a \in {}, b \in [i \in {1} |-> {2}][3] : FALSE
Next == x' = x
====
INIT Init
NEXT Next
