\* options: -strict -noGenerateSpecTE
\* semantics: TLC cannot check \EE; Set(2) is no subaction of Set(1)
\* A refusal: at x = 0, Set(2) steps to 2, which Next does not.
\* By hand; recheck against manyan-sem once it decides \EE.
---- MODULE strict_ee_unclosed_args ----
EXTENDS Naturals
VARIABLE x
Set(n) == x = 0 /\ x' = n
Spec == x = 0 /\ [][Set(1) \/ (x = 1 /\ x' = 0)]_x /\ WF_x(Set(2))
P == \EE h : h = 0 /\ [](x = 1 => h = 1) /\ [][h' = 0]_<<h, x>>
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
