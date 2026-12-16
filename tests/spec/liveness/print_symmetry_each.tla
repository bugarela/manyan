---- MODULE print_symmetry_each ----
\* options: -fp 0
\* Under symmetry TLC evaluates a temporal property's conditions on each
\* successor as the actions make it, not the state kept with its
\* fingerprint: both of Init's successors print, each a permutation of
\* the other, then the state itself.
EXTENDS Naturals, TLC
CONSTANT P
VARIABLE f
Init == f = [p \in P |-> 0]
Next == \E p \in P : f[p] < 1 /\ f' = [f EXCEPT ![p] = 1]
Spec == Init /\ [][Next]_f
Prop == <>(PrintT(f) /\ TRUE)
Sym == Permutations(P)
====
CONSTANT P = {a, b}
SPECIFICATION Spec
PROPERTY Prop
SYMMETRY Sym
CHECK_DEADLOCK FALSE
