---- MODULE book_infinite_set ----
\* options: -strict
\* semantics: a finite set differs from Nat, Int, STRING and Seq(S) of S not empty, which are infinite, where TLC fails
EXTENDS Integers, Sequences, TLC
ASSUME PrintT(<<{} = Nat, Nat = {1}, Int = 1..3, STRING = {"a"}, Seq({1}) = {}>>)
ASSUME PrintT(<<{{}, Nat}, {} \in {Nat, {1}}>>)
====
