\* covers: R2
---- MODULE R2_type_error ----
EXTENDS Integers
F(x) == x + 1
P ==
  F("a") = 2
====
