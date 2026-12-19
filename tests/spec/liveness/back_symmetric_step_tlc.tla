---- MODULE back_symmetric_step_tlc ----
\* As TLC without -strict: under symmetry the cycle is printed stuttering
\* at (a :> 0 @@ b :> 1).
EXTENDS Naturals, TLC
CONSTANT P
VARIABLE f
Init == f = [p \in P |-> 0]
Next == \E p, q \in P : f[p] < 1 /\ f' = [f EXCEPT ![p] = f[p] + 1, ![q] = 0]
Spec == Init /\ [][Next]_f /\ SF_f(Next)
Prop0 == []<><<f' # f>>_f
Prop1 == <>[](\A p \in P : f[p] >= 1)
Sym == Permutations(P)
====
CONSTANT P = {a, b}
SPECIFICATION Spec
PROPERTY Prop0
PROPERTY Prop1
SYMMETRY Sym
