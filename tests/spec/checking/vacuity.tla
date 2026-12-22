\* options: -vacuity
\* semantics: TLC has no -vacuity
\* The 3 states are x = 0, 1, 2 with y = 0 (manyan-sem model agrees: x # 4, x # 7,
\* y # 5 and x <= 5 hold). So Never, y = 5 under Reset, x = 7 and WF_vars(Never)
\* never happen; nor the antecedents x > 5 of Inv, x = 4 of Leads and x = 3 of
\* Always. Low's x > i does hold, and Fine's x = 1. Nested's x > 1 holds at
\* x = 2, where x = 0 does not: that antecedent holds in a state, but not
\* where it is evaluated.
---- MODULE vacuity ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Up == x < 2 /\ x' = x + 1 /\ y' = y
Never == x > 9 /\ x' = 0 /\ y' = y
Reset == x = 2 /\ x' = 0 /\ (y' = y \/ (y = 5 /\ y' = 0))
Next == Up \/ Never \/ Reset \/ (x = 7 /\ UNCHANGED vars)
Nested == x > 1 => (x = 0 => y = 1)
Inv == x > 5 => y = 1
Low == \A i \in {1, 2} : x > i => x > 0
Spec == Init /\ [][Next]_vars /\ WF_vars(Next) /\ WF_vars(Never)
Leads == x = 4 ~> x = 0
Always == [](x = 3 => <>(x = 0))
Fine == x = 1 ~> x = 2
====
SPECIFICATION Spec
INVARIANT Inv
INVARIANT Low
INVARIANT Nested
PROPERTY Leads
PROPERTY Always
PROPERTY Fine
CHECK_DEADLOCK FALSE
