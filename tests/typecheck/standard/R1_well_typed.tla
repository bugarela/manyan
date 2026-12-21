\* covers: R1
---- MODULE R1_well_typed ----
EXTENDS Integers
\* @type: Int => Int;
F(x) == x + 1
P == F(1) = 2
====
