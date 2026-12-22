\* options: -strict
\* Under SYMMETRY the check keeps TLC's error.
---- MODULE symmetry_action ----
EXTENDS TLC
CONSTANT P
VARIABLE who
Init == who \in P
Next == who' \in P
Spec == Init /\ [][Next]_who
Ev == <><<who' # who>>_who
Sym == Permutations(P)
====
SPECIFICATION Spec
CONSTANT P = {p1, p2}
SYMMETRY Sym
PROPERTY Ev
CHECK_DEADLOCK FALSE
