---- MODULE symmetry_dropped ----
\* A SYMMETRY set of no more functions than its body's arguments: TLC warns, and applies none.
EXTENDS Naturals, TLC, FiniteSets
CONSTANTS a, b, c
VARIABLE x
Sym == {(a :> b @@ b :> c @@ c :> a)}
Init == x \in {a, b, c}
Next == UNCHANGED x
Inv == x # b
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTANTS a = a b = b c = c
SYMMETRY Sym
