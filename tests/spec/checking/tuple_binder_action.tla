---- MODULE tuple_binder_action ----
\* options: -strict
\* An action's \E over a tuple of names, the set holding tuples of other
\* lengths.
\* semantics: \E <<a, b>> \in S : p ranges over the pairs of S (Specifying
\* Systems 16.1.1), so x' takes 5 and 11; TLC fails ("Argument mismatch in
\* operator application").
EXTENDS Naturals
VARIABLE x
S == {<<1>>, <<2, 3>>, <<1, 2, 3>>, <<5, 6>>}
Init == x = 0
Next == \E <<a, b>> \in S : x' = a + b
Inv == x \in {0, 5, 11}
====
INIT Init
NEXT Next
INVARIANT Inv
