---- MODULE filter_print_nonset ----
\* make fuzz-grid: TLC keeps {x \in S : P} over a non-set S, and fails
\* printing it, as it enumerates S.
EXTENDS Integers, TLC
ASSUME PrintT({x \in 0 : TRUE})
====
