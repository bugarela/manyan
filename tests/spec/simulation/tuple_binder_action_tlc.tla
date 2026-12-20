---- MODULE tuple_binder_action_tlc ----
\* options: -generate num=4 -depth 24 -seed 219
\* As TLC without -strict; in a simulated behavior TLC prints its
\* TLCRuntimeException plainly, not as an unexpected exception.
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
