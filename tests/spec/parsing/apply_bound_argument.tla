---- MODULE apply_bound_argument ----
\* options: -strict
\* semantics: f[x \in S] applies f to the value of x \in S, which SANY takes for a function constructor's bound and rejects
\* After f[, x \in S and <<x>> \in S are expressions as anywhere else.
EXTENDS Naturals, TLC
f == [b \in BOOLEAN |-> IF b THEN "in" ELSE "out"]
x == 1
ASSUME PrintT(<<f[x \in {1, 2}], f[<<x>> \in {<<2>>}]>>)
====
