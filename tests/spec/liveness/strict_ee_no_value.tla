\* options: -strict -noGenerateSpecTE
\* semantics: TLC cannot check \EE; F leaves h free
\* A refusal: h' is free in a step of x.
\* By hand; recheck against manyan-sem once it decides \EE.
---- MODULE strict_ee_no_value ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
P == \EE h : h = 0 /\ [][x' = (x + 1) % 3]_x
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
