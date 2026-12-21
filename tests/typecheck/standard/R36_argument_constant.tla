\* covers: R36
\* semantics: Apalache does not take a constant operator as an argument
---- MODULE R36_argument_constant ----
CONSTANT
  \* @type: Int => Int;
  R(_)
\* @type: (Int => Int) => Int;
F(G(_)) == G(1)
P == F(R)
====
