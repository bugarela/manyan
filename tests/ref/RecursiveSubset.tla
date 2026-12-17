---- MODULE RecursiveSubset ----
\* A recursive operator whose value is a set: SUBSET of 17 elements, which
\* ref keeps unevaluated, pins the set, so finite expansion fixes each call.
EXTENDS Naturals
RECURSIVE Big(_), Small(_)
Big(n) == IF n = 0 THEN SUBSET (1 .. 17) ELSE Big(n - 1)
Small(n) == IF n = 0 THEN SUBSET {"S"} ELSE Small(n - 1)
ASSUME {} \in Big(2)
ASSUME (1 .. 17) \in Big(3)
ASSUME {18} \notin Big(1)
ASSUME Small(2) = {{}, {"S"}}
====
