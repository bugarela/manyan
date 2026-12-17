---- MODULE book_enabled_any_state ----
\* book: §16.2.3 p.312 "ENABLED A ... true in state s iff there is some
\* state t such that s -> t is an A step" (any state, not a reachable or
\* well-typed one); p.313-314 ENABLED (b /\ y' = y) = b — expected No error.
EXTENDS Naturals
VARIABLES x, b, y
Init == x \in 0..1 /\ b \in BOOLEAN /\ y = 0
Next == x' = 1 - x /\ b' \in BOOLEAN /\ y' = y
E1 == ENABLED (x' = 5)
E2 == ~ENABLED (x' \in {})
E3 == (ENABLED (x = 0 /\ x' = 1 - x)) = (x = 0)
E4 == (ENABLED (b /\ y' = y)) = b
E5 == ENABLED UNCHANGED <<x, b, y>>
E6 == (ENABLED (x' = x + 1 /\ x' < 2)) = (x = 0)
E7 == ENABLED (x' = 7 /\ b' = 3)
E8 == ~ENABLED (x' = x + 1 /\ UNCHANGED (x % 2))
====
INIT Init
NEXT Next
INVARIANTS E1 E2 E3 E4 E5 E6 E7 E8
