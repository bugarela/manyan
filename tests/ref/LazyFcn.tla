---- MODULE LazyFcn ----
\* [x \in S |-> e] of a set S ref keeps unevaluated: applied, and its DOMAIN.
EXTENDS Integers
ASSUME [i \in Nat |-> i + 1][3] = 4
ASSUME [i \in Int |-> i * i][-3] = 9
ASSUME 0 \in DOMAIN [i \in Nat |-> 0]
ASSUME -1 \notin DOMAIN [i \in Nat |-> 0]
ASSUME [s \in SUBSET (1 .. 20) |-> s = {}][{}]
====
