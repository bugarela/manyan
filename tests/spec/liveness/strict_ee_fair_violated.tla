\* options: -strict -noGenerateSpecTE
\* semantics: TLC cannot check \EE; with a machine-closed fairness, x reaches 2 and h is 1
\* As strict_ee_violated, on Spec's only fair behavior.
\* By hand; recheck against manyan-sem once it decides \EE.
---- MODULE strict_ee_fair_violated ----
EXTENDS Naturals
VARIABLE x
Next == x < 2 /\ x' = x + 1
Spec == x = 0 /\ [][Next]_x /\ WF_x(Next)
P == \EE h : h = 0 /\ [](x = 2 => h = 0) /\ [][h' = 1 /\ x' # x]_<<h, x>>
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
