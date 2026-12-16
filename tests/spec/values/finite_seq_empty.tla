---- MODULE finite_seq_empty ----
\* IsFiniteSet of a set made of Seq({}), which is {<<>>} and which TLC
\* counts without enumerating it, but as the range of functions on an
\* infinite domain (ValueSemanticsCases' FiniteSeqEmpty*, TLC 1.8.0 at
\* 5e4bb0c).
EXTENDS Naturals, Sequences, FiniteSets, TLC
ASSUME PrintT(IsFiniteSet(Seq({})))
ASSUME PrintT(IsFiniteSet([Seq({}) -> {1, 2}]))
ASSUME PrintT(IsFiniteSet([a : Seq({})]))
ASSUME PrintT(IsFiniteSet(Seq({}) \X {1}))
ASSUME PrintT(IsFiniteSet([Seq({}) -> Nat]))
ASSUME PrintT(IsFiniteSet([Nat -> Seq({})]))
====
CHECK_DEADLOCK FALSE
