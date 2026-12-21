\* covers: R59
\* semantics: Apalache stops on a cycle of definitions as a parse error, exit 255
---- MODULE R59_mutual ----
EXTENDS Integers
RECURSIVE Even(_)
RECURSIVE Odd(_)
\* @type: Int => Bool;
Even(n) == IF n = 0 THEN TRUE ELSE Odd(n - 1)
\* @type: Int => Bool;
Odd(n) == IF n = 0 THEN FALSE ELSE Even(n - 1)
====
