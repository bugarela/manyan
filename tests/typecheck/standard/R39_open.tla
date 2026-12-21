\* covers: R39
---- MODULE R39_open ----
\* @type: { a: Int, r } => Int;
F(x) == x.a
P == F([a |-> 1, b |-> 2])
====
