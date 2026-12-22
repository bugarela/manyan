\* options: -strict -noGenerateSpecTE
\* semantics: TLC cannot check \EE; of a F with fairness Manyan decides nothing
\* A refusal: WF in F is not checked.
\* By hand; recheck against manyan-sem once it decides \EE.
---- MODULE strict_ee_liveness ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
P == \EE h : h = 0 /\ WF_<<h>>(h' = 1 - h)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
