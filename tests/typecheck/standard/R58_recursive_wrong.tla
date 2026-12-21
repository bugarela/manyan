\* covers: R58
---- MODULE R58_recursive_wrong ----
EXTENDS Integers
RECURSIVE Fact(_)
\* @type: Int => Int;
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact("a")
====
