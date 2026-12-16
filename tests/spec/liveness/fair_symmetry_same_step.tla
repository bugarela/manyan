---- MODULE fair_symmetry_same_step ----
\* Under symmetry the state (a :> 0 @@ b :> 1) steps to (a :> 1 @@ b :> 0),
\* which has its fingerprint. Stuttering there meets []<><<f' # f>>_f's
\* negation but not WF_f(Next), and the step meets WF_f(Next) but not the
\* negation: no one step meets both, so no behavior violates it, as
\* without symmetry.
EXTENDS Naturals, TLC
CONSTANT P
VARIABLE f
Init == f = [p \in P |-> 0]
Next == \E p, q \in P : f[p] < 1 /\ f' = [f EXCEPT ![p] = f[p] + 1, ![q] = 0]
Spec == Init /\ [][Next]_f /\ WF_f(Next)
Prop == []<><<f' # f>>_f
Sym == Permutations(P)
V == {f[p] : p \in P}
====
CONSTANT P = {a, b}
SPECIFICATION Spec
PROPERTY Prop
SYMMETRY Sym
