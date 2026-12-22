\* options: -strict -noGenerateSpecTE
\* semantics: TLC cannot check \EE; h holds x's last value, which is not 0 for ever
\* Aux makes h equal x, so h = 0 fails at the first step, x = 1.
\* By hand; recheck against manyan-sem once it decides \EE.
---- MODULE strict_ee_history ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
Aux(v) == v = x /\ [](v = 0) /\ [][v' = x' /\ x' # x]_<<v, x>>
P == \EE h : Aux(h)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
