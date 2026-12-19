---- MODULE set_enumeration_membership_tlc ----
\* As TLC without -strict.
EXTENDS Naturals, TLC
S == {1, 2}
a == 1
e == 2
ASSUME PrintT({a, e \in S})
====
