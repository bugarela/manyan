---- MODULE subset_empty_function ----
\* make fuzz-grid: TLC takes the empty function, however written, for the
\* empty set in SUBSET.
EXTENDS Integers, TLC
ASSUME PrintT(SUBSET <<>>)
ASSUME PrintT(SUBSET [i \in {} |-> 1])
ASSUME PrintT(SUBSET [i \in 1..0 |-> 1] = {{}})
====
