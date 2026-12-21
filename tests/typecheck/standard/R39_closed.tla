\* covers: R39
---- MODULE R39_closed ----
\* @type: { a: Int } => Int;
F(x) == x.a
P == F([a |-> 1, b |-> 2])
====
