---- MODULE strict_big_cap_tlc ----
\* As TLC without -strict: strict_big_cap.
EXTENDS Integers, TLC
ASSUME PrintT(2^479 + 2^479 - 1)
ASSUME PrintT((2^240) * (2^240))
====
