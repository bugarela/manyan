---- MODULE EqSet ----
\* = and # of set expressions: of a set operator's value, and given to a variable.
EXTENDS Naturals
VARIABLE s
Parts(S) == {T \in SUBSET S : T # {}}
Init == s = {}
Next == s = {} /\ \E n \in 1 .. 2 : s' = Parts(1 .. n)
Some == s = {} \/ s = Parts(1 .. 1) \/ Parts(1 .. 2) = s
Small == s # Parts(1 .. 2)
====
