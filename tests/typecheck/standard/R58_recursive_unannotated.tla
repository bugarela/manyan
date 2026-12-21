\* covers: R58
---- MODULE R58_recursive_unannotated ----
EXTENDS Integers
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact("a")
====
