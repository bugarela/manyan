\* options: -strict
\* semantics: TLC cannot handle -+->; hand-derived from Specifying Systems 10.7,
\* to be rechecked with manyan-sem (which says unknown: it checks unfair steps too)
\* The states with x = 1 are on no fair behavior (the step to 2 stays enabled
\* and Next never takes it), so the prefix that would refute P is no
\* behavior's.
---- MODULE while_unfair ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in {1, 2}
        \/ x = 2 /\ x' = 2
Spec == Init /\ [][Next]_x /\ WF_x(x \in {0, 1} /\ x' = x + 1)
P == [](x < 9) -+-> [](x # 1)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
