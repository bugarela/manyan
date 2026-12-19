---- MODULE instance_infix_target_tlc ----
\* As TLC without -strict.
EXTENDS Naturals, TLC
G(a, b) == a >= b
J == INSTANCE InfixLeq WITH \leq <- G
I == INSTANCE InfixLeq WITH <= <- G
ASSUME PrintT(<<I!T, J!T>>)
====
