---- MODULE trace_unrecovered_4 ----
\* A step that reads TLCGet("distinct") is not found again as the trace
\* is rebuilt, where the count has changed: TLC's bug(4), and it exits.
EXTENDS Naturals, TLC
VARIABLE d, y
Init == d = 0 /\ y = 0
Next == d < 4 /\ d' = d + 1 /\ y' \in {TLCGet("distinct") % 3, 7}
Inv == d < 3
====
INIT Init
NEXT Next
INVARIANT Inv
