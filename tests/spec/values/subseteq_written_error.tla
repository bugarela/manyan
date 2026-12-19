---- MODULE subseteq_written_error ----
\* make fuzz-grid: TLC seeks each of S's elements, sorted, in T written as a
\* set, comparing each of T's with it for equality.
EXTENDS Integers, Sequences, TLC
ASSUME PrintT(SUBSET {1} \subseteq {1, 2})
====
