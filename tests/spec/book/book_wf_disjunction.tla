---- MODULE book_wf_disjunction ----
\* book: §8.5.2 p.101 "WF_v(A) /\ WF_v(B) and WF_v(A \/ B) are not
\* equivalent" — expected Temporal property Conj violated: y alternates,
\* so neither A nor C is continuously enabled, while A \/ C always is.
EXTENDS Naturals
VARIABLES x, y
v == <<x, y>>
Spec == x \in 0..1 /\ y \in 0..1 /\ [][x' \in 0..1 /\ y' \in 0..1]_v
A == y = 1 /\ x' = 1 - x /\ y' = y
C == y = 0 /\ x' = 1 - x /\ y' = y
Conj == (WF_v(A) /\ WF_v(C)) => WF_v(A \/ C)
====
SPECIFICATION Spec
PROPERTY Conj
