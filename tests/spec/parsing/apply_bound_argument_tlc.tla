---- MODULE apply_bound_argument_tlc ----
\* As TLC without -strict.
EXTENDS Naturals, TLC
f == [b \in BOOLEAN |-> IF b THEN "in" ELSE "out"]
x == 1
ASSUME PrintT(f[x \in {1, 2}])
====
