---- MODULE spec_two_next_warnings_tlc ----
\* As TLC without -strict.
EXTENDS Naturals
VARIABLES z, w
Spec == z = 0 /\ [][z' = z + 1]_z /\ w = 0 /\ [][UNCHANGED w]_w
====
SPECIFICATION Spec
