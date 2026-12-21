---- MODULE Inner ----
EXTENDS Integers
VARIABLE u
Nx(k) == u < 6 /\ u' = u + k
Fair == LET Five == u' = 5 IN WF_u(Nx(1) /\ Five)
====
