---- MODULE strict_interval_huge ----
\* semantics: TLA+'s Cardinality of the interval is 2^63 + 11; Manyan
\* keeps TLC's 32-bit bound on an interval's size, and stops at it, where
\* its size past 2^63 counted 11 (Specular D-4). TLC: a number too big.
\* options: -strict
EXTENDS Integers, FiniteSets
ASSUME Cardinality((-9223372036854775807 - 1)..10) = 11
====
