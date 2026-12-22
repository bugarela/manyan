---- MODULE RangeBad ----
\* open: Wraps Counts
\* An hour that does not wrap leaves 1..12; a count that falls leaves `Nat`.
EXTENDS Integers, TLAPS
VARIABLES hr, n
TypeOK == hr \in 1..12
Nxt == hr' = hr + 1
THEOREM Wraps == TypeOK /\ Nxt => TypeOK'
  BY DEF TypeOK, Nxt
THEOREM Counts == n \in Nat /\ n' = n - 1 => n' \in Nat
  OBVIOUS
====
