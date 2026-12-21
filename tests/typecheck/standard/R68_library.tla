\* covers: R68
\* semantics: Apalache counts a use of an operator that a module defines, as Any
---- MODULE R68_library ----
EXTENDS TLC
P == Any = 1 /\ 1 = "a"
Q == 2 = "a"
====
