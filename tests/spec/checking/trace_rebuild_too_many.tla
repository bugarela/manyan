---- MODULE trace_rebuild_too_many ----
\* Rebuilding the trace to a violated invariant, TLC keeps every successor
\* of the action, in a vector of at most -maxSetSize states: here 1024 of
\* them, past 100, cut the trace short, a RuntimeException, exit 12.
\* options: -maxSetSize 100
EXTENDS Integers
VARIABLE x
Init == x = {}
Next == x = {} /\ \E s \in SUBSET (1..10) : x' = s
Inv == ~(x = {3})
====
INIT Init
NEXT Next
INVARIANT Inv
