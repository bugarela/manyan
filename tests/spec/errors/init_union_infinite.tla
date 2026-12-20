---- MODULE init_union_infinite ----
\* x \in S \cup T in Init, T not enumerable: TLC enumerates the union
\* before any initial state, and fails.
EXTENDS Integers
VARIABLE x
Init == x \in {1} \cup (Int \ {0})
Next == UNCHANGED x
Inv == x # 1
====
INIT Init
NEXT Next
INVARIANT Inv
