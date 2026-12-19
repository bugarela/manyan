---- MODULE instance_infix_target ----
\* options: -strict
\* semantics: <= <- G substitutes for CONSTANT _ <= _, which SANY looks up as \leq and misses
\* <= and \leq are one operator; SANY looks a substitution's target up as
\* it is spelled.
EXTENDS Naturals, TLC
G(a, b) == a >= b
I == INSTANCE InfixLeq WITH <= <- G
J == INSTANCE InfixLeq WITH \leq <- G
ASSUME PrintT(<<I!T, J!T>>)
====
