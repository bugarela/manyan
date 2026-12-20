---- MODULE enabled_state_primed ----
\* (ENABLED P)' of a state predicate P is P in the next state.
VARIABLES b, c
Init == b = FALSE /\ c = FALSE
Next == b = FALSE /\ b' = TRUE /\ c' = (ENABLED b)'
Inv == c = FALSE
====
INIT Init
NEXT Next
INVARIANT Inv
