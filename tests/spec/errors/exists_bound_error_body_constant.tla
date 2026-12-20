---- MODULE exists_bound_error_body_constant ----
\* \E q \in S : P, P false and free of q: TLC evaluates S first, and
\* fails there.
EXTENDS Integers, Sequences
VARIABLE x
Init == x = FALSE
Next == UNCHANGED x
Inv == ~\E q \in <<>>[1] : x
====
INIT Init
NEXT Next
INVARIANT Inv
