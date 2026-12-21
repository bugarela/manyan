\* covers: R58
\* semantics: Apalache does not find ApaFoldSet or ApaFoldSeqLeft in a recursive operator
---- MODULE R58_recursive_fold ----
EXTENDS Apalache
RECURSIVE F(_)
\* @type: Int => Int;
F(n) == IF n = 0 THEN 1 ELSE ApaFoldSet(LAMBDA x, y : x, 1, {F(0)})
====
