---- MODULE fcn_wrong_arity_let ----
A == LET F[<<x, y>> \in {1} \X {2}] == y IN F[1, 2]
====
