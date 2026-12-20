---- MODULE error_tableau_later_group ----
\* fuzz live seed 212: Head(<<>>) in the tableau of the property's second
\* group, on the successors of the initial state, which the first group's
\* graph (no state, as s = 1 falsifies it) does not have: TLC prints the
\* expressions it was evaluating.
EXTENDS Naturals, Sequences
VARIABLE s
Succ == <<{2, 4}, {2}, {}, {1, 4}>>
Init == s \in {1}
Next == s' \in Succ[s]
Spec == Init /\ [][Next]_s
P == ((s \in {1, 4}) /\ [](Head(<<>>) = s)) \/ (s \in {1})
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
