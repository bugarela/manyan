---- MODULE PrintTSet ----
\* PrintT(S) == TRUE (TLC.tla), of a set enumerated or kept unevaluated.
EXTENDS Naturals, TLC
ASSUME PrintT({1, 2})
ASSUME PrintT(SUBSET (1 .. 20))
ASSUME PrintT(Nat)
ASSUME PrintT([Nat -> {}])
ASSUME PrintT({x \in Nat : x > 1}) /\ PrintT([a : 1 .. 3])
====
