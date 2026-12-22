\* options: -strict -noGenerateSpecTE
\* semantics: TLC cannot check \EE; definitions over the hidden variable in an instance
\* c = 1 initially fails ~Full at x = 0; c = 0 is 1 at x = 1 and 0 at x = 2, where Full is wanted.
\* By hand; recheck against manyan-sem once it decides \EE.
---- MODULE strict_ee_cache_violated ----
EXTENDS Naturals
VARIABLE x
Init2 == x = 0
Spec == Init2 /\ [][x' = (x + 1) % 3]_x
I(c) == INSTANCE strict_ee_flag
\* both values of c live: it alternates with x's steps
Good == \EE c : I(c)!Spec
\* of the two, c = 1 initially dies at once, the other where x is 1
Bad == \EE c : I(c)!Spec /\ [](x = 0 => ~I(c)!Full) /\ [](x = 2 => I(c)!Full)
Q == \EE h : h \in 0..1 /\ [](x = 2 => h = 0) /\ [][h' = 1 - h /\ x' # x]_<<h, x>>
Nest == \EE k : k = 0 /\ [](k = 0) /\ [][k' = 0]_<<k, x>> /\ Q
====
SPECIFICATION Spec
PROPERTY Bad
CHECK_DEADLOCK FALSE
