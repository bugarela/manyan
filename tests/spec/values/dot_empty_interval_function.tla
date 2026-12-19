---- MODULE dot_empty_interval_function ----
\* make fuzz-grid: [i \in 1..0 |-> i] is TLC's function over the interval
\* 1..0, empty: a field of it fails as of a function over integers.
EXTENDS Integers, TLC
ASSUME PrintT([i \in 1..0 |-> i].a)
====
