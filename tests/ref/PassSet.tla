---- MODULE PassSet ----
\* A set passed as an argument: Bound's S takes one, as a call passes it
\* a set, and In's T, as Bound passes S on.
EXTENDS Naturals
VARIABLE x
Evens == {n \in Nat : n % 2 = 0}
In(n, T) == n \in T
Bound(n, S) == In(n, S) /\ n < 4
Init == x = 0
Next == LET Odds == {n \in Nat : n % 2 = 1} IN Bound(x, Evens) /\ ~In(x, Odds) /\ x' = x + 2
Small == x # 4
====
