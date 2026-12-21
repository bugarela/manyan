\* covers: R28
---- MODULE R28_row ----
\* @type: { a: Int, b } => Int;
F(r) == r.a
P == F([a |-> 1, c |-> 2]) = F([a |-> 1])
====
