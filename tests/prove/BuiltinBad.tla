---- MODULE BuiltinBad ----
\* open: Moves
\* A step that may change `n` need not keep it in `Nat`.
EXTENDS Integers, TLAPS
VARIABLES n, i, b, s
vars == <<n, i, b, s>>
TypeOK == n \in Nat /\ i \in Int /\ b \in BOOLEAN /\ s \in STRING
THEOREM Moves == TypeOK /\ UNCHANGED <<i, b, s>> => TypeOK'
  BY DEF TypeOK
====
