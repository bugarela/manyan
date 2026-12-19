---- MODULE book_integers_tlc ----
\* As TLC without -strict.
EXTENDS Integers, TLC
ASSUME PrintT(2147483647 + 2)
====
