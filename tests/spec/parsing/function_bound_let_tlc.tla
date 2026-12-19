---- MODULE function_bound_let_tlc ----
\* As TLC without -strict.
EXTENDS Naturals, TLC
F[x \in LET y == 1 IN {y, y + 1}] == x + 1
ASSUME PrintT(F)
====
