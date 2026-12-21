\* covers: R52
---- MODULE R52_too_general_use ----
EXTENDS Integers
\* @type: a => a;
F(x) == x + 1
P == F("a")
====
