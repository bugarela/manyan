---- MODULE fcnset_union_interval_nat_cardinality ----
\* fuzz seed 149 (#133 item 4): the size of [S -> T] asks whether S is
\* empty; for S a UNION TLC enumerates its sets, sorted: 2..4 and Nat do
\* not compare.
EXTENDS Naturals, FiniteSets, TLC
ASSUME PrintT(Cardinality([(UNION {(2..4), Nat}) -> {}]) \div 2)
====
