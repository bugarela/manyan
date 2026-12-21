\* covers: R22
\* semantics: Apalache overflows the stack on an alias that uses itself
---- MODULE R22_itself ----
\* @typeAlias: ONE = Set(ONE);
P == 1
====
