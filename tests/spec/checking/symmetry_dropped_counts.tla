---- MODULE symmetry_dropped_counts ----
\* As symmetry_dropped, the states counted.
EXTENDS Naturals, TLC, FiniteSets
CONSTANTS a, b, c
VARIABLE x
Sym == {a :> b @@ b :> a, b :> c @@ c :> b}
Init == x \in {a, b, c}
Next == UNCHANGED x
Inv == x # b
====
INIT Init
NEXT Next
CONSTANTS a = a b = b c = c
SYMMETRY Sym
