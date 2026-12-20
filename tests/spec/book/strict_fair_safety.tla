---- MODULE strict_fair_safety ----
\* semantics: TLC checks Safe without the fairness, and finds it violated.
\* -strict: a property's safety parts, []P, [][A]_v and a state predicate,
\* are checked with the fairness, as manyan-sem decides them: SF_x(B)
\* rules out each behavior that reaches x = 2, so Safe holds; WF_x(Back)
\* leaves behaviors, and [][x' = 1]_x fails on the step back to 0, shown
\* with a cycle the fairness meets.
\* options: -strict
EXTENDS Naturals
VARIABLE x
B == x = 2 /\ x' = 5
Back == x' = 1 - x
Spec == x = 0 /\ [][Back \/ (x = 1 /\ x' = 2)]_x /\ SF_x(B) /\ WF_x(Back)
Safe == [](x # 2) /\ [][x' # 2]_x /\ x = 0
Step == [][x' = 1]_x
====
SPECIFICATION Spec
PROPERTY Safe
PROPERTY Step
