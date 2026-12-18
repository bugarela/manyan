---- MODULE pick_successor_joined ----
\* A state PickSuccessor marks explored is seen, also where a worker that
\* joins (-join) finds a step to it: 301 states, not 302.
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x \in 1..300
Next == \/ x = 1 /\ x' = 0 /\ PickSuccessor(FALSE)
        \/ x = 2 /\ x' = 0
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
