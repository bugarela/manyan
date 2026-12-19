---- MODULE except_interval_function_key ----
\* An EXCEPT of [i \in S |-> e], S an interval, at a key that is not an
\* integer fails, as TLC makes it a function over the interval; of the
\* empty one too, where Manyan warned that the key was not in the domain.
EXTENDS Integers, TLC
ASSUME PrintT([[i \in 1..0 |-> i] EXCEPT !["x"] = 1])
====
