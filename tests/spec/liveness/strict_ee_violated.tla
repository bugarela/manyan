\* options: -strict -noGenerateSpecTE
\* semantics: TLC cannot check \EE; h is 1 from x's first step, and x = 2 wants 0
\* h is 0 at first and 1 after every step of x, as no step of h alone is allowed,
\* so []P fails at x = 2, after two steps.
\* By hand; recheck against manyan-sem once it decides \EE.
---- MODULE strict_ee_violated ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
P == \EE h : h = 0 /\ [](x = 2 => h = 0) /\ [][h' = 1 /\ x' # x]_<<h, x>>
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
