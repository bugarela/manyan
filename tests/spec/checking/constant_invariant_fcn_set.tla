---- MODULE constant_invariant_fcn_set ----
\* A constant invariant that is FALSE, over a set of functions, is TLC's
\* error before the search.
VARIABLE x
Init == x = 0
Next == x' = x
Inv == {[i \in {1} |-> 1]} = {}
====
INIT Init
NEXT Next
INVARIANT Inv
