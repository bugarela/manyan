---- MODULE folds_lambda_state ----
\* A fold whose LAMBDA reads the state, beside a conjunct that reads it
\* too: the fold is of the state, not a constant computed once. Its op is
\* commutative and associative, so the order TLC folds in does not matter:
\* x = -1 holds, x = 0 does not.
EXTENDS Integers, Functions
VARIABLES x, stop
Init == x \in {-1, 0} /\ stop = <<"ret", 0>>
Next == UNCHANGED <<x, stop>>
Inv == stop[2] = 0 /\ FoldFunction(LAMBDA a, b : a + b + x, 0, <<-1, 1>>) = -2
====
INIT Init
NEXT Next
INVARIANT Inv
