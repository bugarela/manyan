---- MODULE cup_written_error ----
\* make fuzz-grid: TLC seeks each of T's elements in S, written as a set, in
\* the order written: {1} is the first it compares with 2.
EXTENDS Integers, Sequences, TLC
ASSUME PrintT({{1}, {}} \cup {2})
====
