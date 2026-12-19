---- MODULE tuple_binder_action_tlc ----
\* As TLC without -strict.
EXTENDS Naturals
VARIABLE x
S == {<<1>>, <<2, 3>>, <<1, 2, 3>>, <<5, 6>>}
Init == x = 0
Next == \E <<a, b>> \in S : x' = a + b
Inv == x \in {0, 5, 11}
====
INIT Init
NEXT Next
INVARIANT Inv
