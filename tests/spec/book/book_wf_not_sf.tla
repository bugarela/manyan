---- MODULE book_wf_not_sf ----
\* book: §8.6 p.106 "Strong fairness ... continually enabled" — expected
\* Temporal property WFimpliesSF violated: A is enabled (y = 1) infinitely
\* often but not continuously, and never taken.
EXTENDS Naturals
VARIABLES x, y
v == <<x, y>>
Spec == x \in 0..1 /\ y \in 0..1 /\ [][x' \in 0..1 /\ y' \in 0..1]_v
A == y = 1 /\ x' = 1 - x /\ y' = y
WFimpliesSF == WF_v(A) => SF_v(A)
====
SPECIFICATION Spec
PROPERTY WFimpliesSF
