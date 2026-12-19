---- MODULE cap_written_error ----
\* make fuzz-grid: TLC seeks each of S's elements in T, written as a set it
\* has not normalized, comparing each of T's with it for equality.
EXTENDS Integers, Sequences, TLC
ASSUME PrintT({"a"} \cap {1, 2})
====
