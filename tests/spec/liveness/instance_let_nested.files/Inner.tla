---- MODULE Inner ----
EXTENDS Integers
VARIABLE u
Nx(k) == u < 6 /\ u' = u + k
Fair == \A i \in {5} : LET Set(k) == u' = k IN LET Five == Set(i) IN WF_u(Nx(1) /\ Five)
====
