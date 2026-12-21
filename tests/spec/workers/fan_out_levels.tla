---- MODULE fan_out_levels ----
\* Fifty states of 30000 successors, each level after them of 30000
\* states of one: a level's claim table is sized by its states, not by
\* all the states found, which grew it to 1 GB (2 GB at 200 levels).
EXTENDS Naturals
VARIABLES l, y
Init == l = 0 /\ y = 0
Next == l < 100 /\ l' = l + 1 /\ IF y = 0 THEN y' \in 1..30000 ELSE y' = 0
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
