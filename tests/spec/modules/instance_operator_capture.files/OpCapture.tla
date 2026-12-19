---- MODULE OpCapture ----
CONSTANT F(_)
D(n) == LET G(z) == 100 IN F(n)
E(n) == \E G \in {1} : F(n) = 2
====
