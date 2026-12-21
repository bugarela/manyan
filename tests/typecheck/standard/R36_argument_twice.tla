\* covers: R36
\* semantics: Apalache gives an operator with variables in its type one type where it is an argument twice
---- MODULE R36_argument_twice ----
F(G(_), x) == G(x) = x
Id(x) == x
P == F(Id, 1) /\ F(Id, "a")
====
