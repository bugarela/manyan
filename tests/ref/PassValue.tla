---- MODULE PassValue ----
\* A value passed as an argument by a name another definition's LET has, of a
\* function on Nat, neither Core nor a set: Use's j takes a value.
EXTENDS Naturals
VARIABLE x
Squares == LET g == [n \in Nat |-> n * n] IN g[3]
Use(j) == j + x
Init == x = 0
Next == \E g \in {1, 2} : x' = Use(g) /\ x < 5
Small == x < 4
====
