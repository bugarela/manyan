---- MODULE field_of_integer_domain ----
\* make fuzz-grid: a field of a function over an interval is TLC's
\* "integer domain" error, as of a tuple.
EXTENDS Integers, TLC
ASSUME PrintT([i \in 1..2 |-> i].a)
====
