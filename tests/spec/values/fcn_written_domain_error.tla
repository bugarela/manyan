---- MODULE fcn_written_domain_error ----
\* make fuzz-grid: TLC seeks an argument in the domain of [x \in S |-> e],
\* S written as a set, as written: "b" is the first it compares with 1.
EXTENDS Integers, Sequences, TLC
ASSUME PrintT([k \in {"b", "a"} |-> 1][1])
====
