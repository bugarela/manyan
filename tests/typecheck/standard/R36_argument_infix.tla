\* covers: R36
---- MODULE R36_argument_infix ----
\* @type: ((a, a) => Bool, a) => Bool;
F(G(_, _), x) == G(x, x)
P == F(=, "a")
====
