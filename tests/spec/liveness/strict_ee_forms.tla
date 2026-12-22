\* options: -strict -noGenerateSpecTE
\* semantics: TLC cannot check \EE; instances, operators of the hidden variable, several of them
\* Good: c counts 0, 1 in h-only steps and in steps with x: x changes when c = 1.
\* Hist: h takes x's value at each step. Two: h and k swap, so stay different.
\* Nest: h and k both take x's value at each step.
\* By hand; recheck against manyan-sem once it decides \EE.
---- MODULE strict_ee_forms ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = 1 - x]_x
Inner(c) == INSTANCE strict_ee_counter
\* a counter hidden behind x, which changes on each second step of it
Good == \EE c : Inner(c)!Spec
\* a history variable: the value x had
Aux(v) == v = 0 /\ [][v' = x /\ x' # x]_<<v, x>>
Hist == \EE h : Aux(h)
Two == \EE h, k : h = 0 /\ k = 1 /\ [](h # k) /\ [][h' = k /\ k' = h /\ x' # x]_<<h, k, x>>
Nest == \EE h : h = 0 /\ \EE k : k = h /\ [][h' = x /\ k' = x /\ x' # x]_<<h, k, x>>
====
SPECIFICATION Spec
PROPERTY Good
PROPERTY Hist
PROPERTY Two
PROPERTY Nest
CHECK_DEADLOCK FALSE
