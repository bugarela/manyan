\* options: -strict -noGenerateSpecTE
\* semantics: TLC cannot check \EE; h may step while x stutters (Lamport, The Temporal Logic of Actions, (49))
\* Toggle: h = 0, 1, 0, ... with x, one of each per step of x.
\* Between: each step of x is preceded by a step of h alone, from 0 to 1, and returns h to 0.
\* By hand; recheck against manyan-sem once it decides \EE.
---- MODULE strict_ee_holds ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
Toggle == \EE h : h = 0 /\ [][h' = 1 - h /\ x' # x]_<<h, x>>
\* x moves only after a step of h alone
Between == \EE h : h = 0 /\ [][(h = 0 /\ h' = 1 /\ UNCHANGED x) \/
                              (h = 1 /\ h' = 0 /\ x' = (x + 1) % 3)]_<<h, x>>
====
SPECIFICATION Spec
PROPERTY Toggle
PROPERTY Between
CHECK_DEADLOCK FALSE
