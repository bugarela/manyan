\* options: -strict -noGenerateSpecTE
\* semantics: TLC cannot check \EE; with a machine-closed fairness, x reaches 2 with h still 0
\* x goes 0, 1, 2; h stays 0, as [](x < 2 => h = 0) and [][h' = 0] say.
\* By hand; recheck against manyan-sem once it decides \EE.
---- MODULE strict_ee_fair ----
EXTENDS Naturals
VARIABLE x
Next == x < 2 /\ x' = x + 1
Spec == x = 0 /\ [][Next]_x /\ WF_x(Next)
P == \EE h : h = 0 /\ [](x < 2 => h = 0) /\ [][h' = 0]_<<h, x>>
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
