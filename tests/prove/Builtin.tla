---- MODULE Builtin ----
\* open:
\* `Nat`, `Int`, `BOOLEAN` and `STRING` are the same set before a step and after.
EXTENDS Integers, TLAPS
VARIABLES n, i, b, s
vars == <<n, i, b, s>>
TypeOK == n \in Nat /\ i \in Int /\ b \in BOOLEAN /\ s \in STRING
THEOREM Stays == TypeOK /\ UNCHANGED vars => TypeOK'
  BY DEF TypeOK, vars
====
