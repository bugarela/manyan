---- MODULE label_nested ----
\* A label on a labeled expression: l :: m :: e names e by l and l!m.
EXTENDS Naturals
A == l :: m :: 1 + 2
B == l :: (m :: 3)
C(y) == \A x \in {y} : l(x) :: m :: x = y
ASSUME A!l!m = 3 /\ B!l = 3 /\ B!l!m = 3 /\ C(4)!l(4)!m
====
