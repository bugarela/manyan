\* A symmetry function maps model values to model values: 1 is none.
---- MODULE symmetry_not_model_values ----
EXTENDS Naturals, TLC
CONSTANT none
VARIABLES x, y
S == {none, 1}
Sym == Permutations(S)
Init == x \in S /\ y = none
Next == y' \in S /\ x' = x
Inv == x = 1 => y # 1
====
CONSTANT none = none
SYMMETRY Sym
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
