---- MODULE fan_out_level ----
\* One state of 30000 successors, then a level of 30000 states of none:
\* the workers' claim table for that level is sized by the states found,
\* not by the last level's successors times its states (4 GB).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' \in 1..30000
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
