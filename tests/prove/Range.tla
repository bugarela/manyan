---- MODULE Range ----
\* open:
\* Integers in a range, and in `Nat`, through a step that adds to them.
EXTENDS Integers, TLAPS
VARIABLES hr, n
TypeOK == hr \in 1..12
Nxt == hr' = IF hr # 12 THEN hr + 1 ELSE 1
THEOREM Wraps == TypeOK /\ Nxt => TypeOK'
  BY DEF TypeOK, Nxt
THEOREM Counts == n \in Nat /\ n' = n + 1 => n' \in Nat
  OBVIOUS
====
