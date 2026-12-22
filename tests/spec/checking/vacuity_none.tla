\* options: -vacuity
\* semantics: TLC has no -vacuity
\* Every part does something: nothing is warned of.
---- MODULE vacuity_none ----
EXTENDS Naturals
VARIABLE x
Up == x < 2 /\ x' = x + 1
Down == x = 2 /\ x' = 0
Inv == \A i \in {0, 1} : x > i => x > 0
Spec == x = 0 /\ [][Up \/ Down]_x /\ WF_x(Up) /\ WF_x(Down)
Back == x = 2 ~> x = 0
====
SPECIFICATION Spec
INVARIANT Inv
PROPERTY Back
