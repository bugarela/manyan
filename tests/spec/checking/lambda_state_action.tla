---- MODULE lambda_state_action ----
\* An action whose LAMBDA reads the state: x' is computed in each state.
EXTENDS Integers, Sequences
VARIABLES x, stop
Init == x \in {-1, 0} /\ stop = <<"ret", 0>>
Next == stop[2] = 0 /\ x' = Len(SelectSeq(<<-1, 1>>, LAMBDA b : b # x)) /\ UNCHANGED stop
Inv == x # 2
====
INIT Init
NEXT Next
INVARIANT Inv
