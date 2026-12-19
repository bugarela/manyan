---- MODULE seq_written_error ----
\* make fuzz-grid: TLC seeks each element of a tuple in S of Seq(S), written
\* as a set, as written: {1} is the first it compares with 1.
EXTENDS Integers, Sequences, TLC
ASSUME PrintT(<<1>> \in Seq({{1}, {}}))
====
