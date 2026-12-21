---- MODULE Inner ----
EXTENDS Integers
VARIABLE u
Nx(k) == u < 6 /\ u' = u + k
Fair == LET N1 == Nx(1) IN WF_u(N1)
Applied == LET N1(k) == Nx(k) IN SF_u(N1(1))
====
