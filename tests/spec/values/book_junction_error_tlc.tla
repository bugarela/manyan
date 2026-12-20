---- MODULE book_junction_error_tlc ----
\* As TLC without -strict: the error in the first operand stops it.
EXTENDS Integers, TLC
ASSUME PrintT((1 \div 0 = 1) /\ FALSE)
====
