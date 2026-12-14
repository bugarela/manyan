---- MODULE assign_formula_mixed ----
EXTENDS Naturals
VARIABLES x
Init == x = 0
Next == x' = x + 1 /\ x' = "a"
TypeOK == x \in 0..3
====
INIT Init
NEXT Next
INVARIANT TypeOK
