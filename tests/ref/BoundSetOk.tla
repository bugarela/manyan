---- MODULE BoundSetOk ----
\* BoundSet's twin: the same of a quantifier inside another, and of a list
\* whose sets name none of it.
EXTENDS Naturals
VARIABLE v
A == \A x \in {1, 2} : \E y \in {x} : x = y
B == \E x \in {1, 2}, y \in {1, 2} : x = y
Init == v = 0 /\ A /\ B
Next == v' = v
====
