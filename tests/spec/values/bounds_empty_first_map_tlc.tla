---- MODULE bounds_empty_first_map_tlc ----
\* As TLC without -strict: each bound's set is evaluated before any binds,
\* so the second set's error is reported though the first is empty.
EXTENDS Naturals
VARIABLE x
Init == x \in { <<a, b>> : a \in {}, b \in [i \in {1} |-> {2}][3] }
Next == x' = x
====
INIT Init
NEXT Next
