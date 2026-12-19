---- MODULE set_of_all_membership_tlc ----
\* As TLC without -strict.
EXTENDS Naturals, TLC
S == {1, 2}
ASSUME PrintT({(1 \in S) : y \in 1..3})
ASSUME PrintT({1 \in S : y \in 1..3})
====
