---- MODULE strict_big_constant_tlc ----
\* As TLC without -strict: strict_big_constant, Java's NumberFormatException.
EXTENDS Integers, TLC
CONSTANT K
ASSUME PrintT(K = 2^70)
ASSUME PrintT({K, -K})
====
CONSTANT K = 1180591620717411303424
