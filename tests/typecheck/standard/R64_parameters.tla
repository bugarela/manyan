\* covers: R64
\* semantics: Apalache types an instance with parameters
---- MODULE R64_parameters ----
I(N) == INSTANCE R64_parameters_A
P == I(1)!Q = 2
====
