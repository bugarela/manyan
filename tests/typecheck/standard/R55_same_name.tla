\* covers: R55
\* semantics: Apalache ends in an exception where a LET definition has the name of a later one
---- MODULE R55_same_name ----
F(x) == LET G(y) == y IN G(x)
G == 1
====
