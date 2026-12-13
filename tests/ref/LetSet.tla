---- MODULE LetSet ----
\* LET of a set expression: of an operator, a set and an expression bound.
EXTENDS Naturals, FiniteSets
VARIABLE s
Parts(S) == LET Big(T) == Cardinality(T) >= 2 IN {T \in SUBSET S : Big(T)}
Pairs(n) == LET N == 1 .. n IN LET P == N \X N IN {p \in P : p[1] < p[2]}
Init == s = {}
Next == s = {} /\ \E T \in Parts(1 .. 3) : s' = T
TypeOK == s \in SUBSET (1 .. 3)
Few == \A p \in Pairs(Cardinality(s)) : p[2] <= 2
====
