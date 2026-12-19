---- MODULE except_empty_tuple_tlc ----
\* As TLC without -strict.
EXTENDS Integers, TLC
ASSUME PrintT([<<>> EXCEPT !["a"] = 1])
ASSUME PrintT([<<>> EXCEPT !["a"].b = 1] = [i \in {} |-> 1])
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
