\* Under symmetry the liveness check generates each state's successors
\* again; a successor's value at the address another had held is not that
\* one's to fingerprint, so the fair cycle t = 0, 1, 2 is found.
---- MODULE symmetry_fair_cycle ----
EXTENDS Naturals, TLC
CONSTANT S
VARIABLES p, t
Sym == Permutations(S)
Init == p \in S /\ t = <<0>>
Next == p' = p /\ t' = <<(t[1] + 1) % 3>>
Spec == Init /\ [][Next]_<<p, t>> /\ WF_<<p, t>>(Next)
P == <>(t[1] = 5)
====
CONSTANT S = {a, b}
SPECIFICATION Spec
PROPERTY P
SYMMETRY Sym
