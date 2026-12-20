---- MODULE fcnset_union_nat_cardinality ----
\* As TLC: the size of [S -> T] asks whether S is empty, and for S a UNION
\* it enumerates its sets, sorted: {0} and Nat do not compare.
EXTENDS Naturals, FiniteSets, TLC
ASSUME PrintT([x0 \in {0, 2} |-> Cardinality([(UNION {{0}, Nat}) -> {}])])
====
