---- MODULE symmetry_kept ----
\* As symmetry_dropped, a set of more functions than arguments, which counts.
EXTENDS Naturals, TLC, FiniteSets
CONSTANTS a, b, c
VARIABLE x
Sym == Permutations({a, b}) \cup Permutations({b, c}) \cup Permutations({a, c})
Init == x \in {a, b, c}
Next == UNCHANGED x
Inv == x # b
====
INIT Init
NEXT Next
CONSTANTS a = a b = b c = c
SYMMETRY Sym
