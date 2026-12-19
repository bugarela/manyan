---- MODULE book_values_seq_tlc ----
\* As TLC without -strict.
EXTENDS Integers, Sequences, TLC
ASSUME PrintT(<<<<>> \in Seq({}), <<1>> \in Seq({})>>)
ASSUME PrintT(Seq({}) = {<<>>})
====
