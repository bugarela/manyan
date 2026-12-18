---- MODULE coverage_results_full ----
\* Successors that fill a worker's results (as in make test-claims), with
\* coverage: the worker's counts come back once the search has merged them.
\* options: -coverage 1
EXTENDS Naturals
VARIABLE x
Init == x \in 0..299
Next == x < 300 /\ \E i \in 1..2000 : x' = 300 + (i % 300)
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
