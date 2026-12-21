---- MODULE definition_value_calls ----
\* The configuration's value for a definition, however it is called.
EXTENDS Integers, FiniteSets
RECURSIVE Fac(_)
Fac(n) == IF n = 0 THEN 1 ELSE n * Fac(n - 1)
Evens(n) == Cardinality({i \in 0..n : i % 2 = 0})
Row(n) == Cardinality({i \in 0..n : i > 0})
V(a) == a
Ap(F(_), a) == F(a)
I == INSTANCE Inner WITH c <- 3
J(k) == INSTANCE Inner WITH c <- k
K == INSTANCE Holder WITH F <- V
L == INSTANCE Holder WITH F <- Row
ASSUME Fac(3) = 9 /\ Evens(4) = 8 /\ Row(1) = 70 /\ Row(2) = 71
ASSUME I!G(1) = 50 /\ J(7)!G(1) = 50 /\ I!H(1) = 5
ASSUME Ap(V, 1) = 5 /\ Ap(Row, 2) = 71 /\ Ap(Evens, 0) = 8 /\ Ap(Fac, 0) = 9
ASSUME Ap(I!G, 1) = 50 /\ Ap(I!H, 2) = 6
ASSUME K!At(1) = 5 /\ L!At(1) = 70
====
CONSTANTS
  Fac = 9
  Evens = 8
  Row(1) = 70
  Row(2) = 71
  V = 5
  G = [Inner] 50
  H(1) = [Inner] 5
  H(2) = [Inner] 6
