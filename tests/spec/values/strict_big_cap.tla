---- MODULE strict_big_cap ----
\* semantics: TLA+'s 2^480 is an integer; -strict computes integers to
\* 480 bits, and past them gives TLC's overflow error, not a wrong value.
\* options: -strict
EXTENDS Integers, TLC
ASSUME PrintT(2^479 + 2^479 - 1)
ASSUME PrintT((2^240) * (2^240))
====
