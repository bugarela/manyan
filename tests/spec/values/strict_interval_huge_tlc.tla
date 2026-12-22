---- MODULE strict_interval_huge_tlc ----
\* As TLC without -strict: strict_interval_huge, a number too big.
EXTENDS Integers, FiniteSets
ASSUME Cardinality((-9223372036854775807 - 1)..10) = 11
====
