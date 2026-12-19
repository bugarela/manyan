---- MODULE jit_tuple_bound_tlc ----
\* As TLC without -strict.
EXTENDS Naturals
VARIABLES v, n
Init == v = {<<1>>, <<5, 6>>} /\ n = 0
Next == n < 3 /\ n' = n + 1 /\ v' = v
Inv == n < 2 \/ ((CHOOSE <<x, y>> \in v : n >= 0) = <<1>> /\ {<<x, y>> \in v : n >= 0} = v)
====
INIT Init
NEXT Next
INVARIANT Inv
