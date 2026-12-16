---- MODULE lambda_state_invariant ----
\* An invariant whose LAMBDA reads the state, beside a conjunct that reads
\* it too: the LAMBDA is of the state, not a constant computed once.
\* Found by Tanny's fuzzer.
EXTENDS Integers, Sequences
VARIABLES x, stop
Init == x \in {-1, 0} /\ stop = <<"ret", 0>>
Next == UNCHANGED <<x, stop>>
Inv == stop[2] = 0 /\ Len(SelectSeq(<<-1, 1>>, LAMBDA b : b # x)) = 1
====
INIT Init
NEXT Next
INVARIANT Inv
