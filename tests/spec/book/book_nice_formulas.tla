---- MODULE book_nice_formulas ----
\* book: §14.2.4 p.236-237 "TLC can therefore evaluate the temporal formula
\* \A i \in 1..N : <>(y = i) => WF_y((y' = y + 1) /\ (y >= i))", and a
\* temporal state formula \A i \in 1..N : [](... \E j \in 1..i : <>(y = j))
\* — expected No error.
EXTENDS Naturals
CONSTANT N
VARIABLE y
Spec == y = 0 /\ [][y' = (y + 1) % 4]_y /\ WF_y(y' = (y + 1) % 4)
P == \A i \in 1..N : <>(y = i) => WF_y((y' = y + 1) /\ (y >= i))
Q == \A i \in 1..N : [](y = i => \E j \in 1..i : <>(y = j))
R == \A i \in 1..N : <>(y = i) => SF_y((y' = y + 1) /\ (y >= i))
====
CONSTANT N = 2
SPECIFICATION Spec
PROPERTIES P Q R
