---- MODULE error_under_prime_trace ----
\* An error under a prime, then the behavior to it: Init is evaluated again
\* to rebuild its state, and g with each x, where Manyan kept g as of the
\* prime it failed in, found no x = 2 and reported TLC's bug (fuzz_lets).
EXTENDS Integers
VARIABLES x
Init == LET g == {x, 1} IN x \in 0..2 /\ 2 \in g
Next == x' \in 0..2 /\ (CHOOSE n \in 1..3 : n > x + 5)' > 0
====
INIT Init
NEXT Next
