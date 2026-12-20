---- MODULE strict_big_itf ----
\* semantics: a trace's #bigint past 64 bits is the integer it writes,
\* as in TLA+; without -strict it is TLC's overflow.
\* options: -strict -deadlock -validateTrace trace.itf.json
EXTENDS Integers
VARIABLE x
Init == x = 2^62
Next == x' = x * 4 + 1
====
INIT Init
NEXT Next
