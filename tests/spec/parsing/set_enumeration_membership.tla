---- MODULE set_enumeration_membership ----
\* options: -strict
\* semantics: {a, e \in S} and {<<1, 2>> \in S} enumerate, which SANY reads as binders and rejects
\* Without a colon, braces around a list are a set enumeration: its last
\* element may be a membership, whose left side is any expression.
EXTENDS Naturals, TLC
S == {1, 2}
T == {<<1, 2>>}
a == TRUE
e == 2
b == 1
ASSUME PrintT({a, e \in S})
ASSUME PrintT({<<1, 2>> \in T})
ASSUME PrintT({<<b, e>> \in T})
====
