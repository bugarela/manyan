---- MODULE strict_ee_counter ----
EXTENDS Naturals
VARIABLES x, c
Spec == x = 0 /\ c = 0 /\ [][c' = (c + 1) % 2 /\ x' = IF c = 1 THEN 1 - x ELSE x]_<<x, c>>
====
