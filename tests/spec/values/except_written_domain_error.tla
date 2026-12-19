---- MODULE except_written_domain_error ----
\* make fuzz-grid: EXCEPT seeks its key in the domain of [x \in S |-> e], S
\* written as a set, each element compared with it for equality.
EXTENDS Integers, Sequences, TLC
ASSUME PrintT([[k \in {"a", "b"} |-> 1] EXCEPT ![1] = 2])
====
