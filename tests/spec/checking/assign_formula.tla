---- MODULE assign_formula ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == /\ x < 3
        /\ x' = x + 1
        /\ IF x = 1 THEN x' = 2 ELSE x' = x + 1
        /\ \/ y' = x /\ y' = x
           \/ y' = 5 /\ y' = 6
           \/ y' = 7 /\ x' = 0
TypeOK == x \in 0..3 /\ y \in 0..7
====
INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
