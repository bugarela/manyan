\* covers: R22
\* semantics: Apalache overflows the stack on an alias that uses itself
---- MODULE R22_cycle ----
\* @typeAlias: one = Set($two);
\* @typeAlias: two = Set($one);
P == 1
====
