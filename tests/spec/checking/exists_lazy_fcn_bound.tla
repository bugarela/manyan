---- MODULE exists_lazy_fcn_bound ----
\* \E f \in {[a \in {n \in Int : P} |-> a]}: the function over a filter of
\* Int is bound, never applied, so TLC never evaluates P.
\* options: -deadlock
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == \E f \in {[a \in {n \in Int : Head(<<>>) = n} |-> a]} : x < 2 /\ x' = x + 1
====
INIT Init
NEXT Next
