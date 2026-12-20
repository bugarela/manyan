---- MODULE apalache_fold_filter_acc ----
\* A fold whose operator returns a filter over its accumulator: each
\* step's set is enumerable, a filter of a filter.
EXTENDS Integers, Apalache
VARIABLE x
L(acc, e) == {f \in <<acc>>[1] : f # e + 5}
Init == x = 0
Next == UNCHANGED x
Inv == ApaFoldSeqLeft(L, {1, 2}, <<1, 2, 3>>) = {1, 2}
====
INIT Init
NEXT Next
INVARIANT Inv
