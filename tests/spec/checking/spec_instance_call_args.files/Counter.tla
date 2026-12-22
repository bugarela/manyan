---- MODULE Counter ----
EXTENDS Integers
VARIABLE u
Nx(k) == u < 6 /\ u' = u + k
In(k) == u = k
Box(k) == [][Nx(k)]_u
Fair(k) == WF_u(Nx(k))
====
