---- MODULE instance_param_constant_level ----
\* I(p) substitutes p for the constant C of a module with a variable: an
\* operator of I that uses C takes p of constant level only, as SANY
\* finds; I(x)!Unused, which does not, is not an error (Specular D-22:
\* I(x)!D was checked, C changing from state to state).
EXTENDS Integers, TLC
VARIABLE x
I(p) == INSTANCE Shifted WITH C <- p, u <- x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == PrintT(<<I(x)!Unused, I(1)!D, I(x)!D>>)
====
INIT Init
NEXT Next
INVARIANT Inv
