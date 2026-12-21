\* covers: R60
---- MODULE R60_constant_operator ----
CONSTANT
  \* @type: a => a;
  R(_)
P == R(1) = 1 /\ R("a") = "a"
====
