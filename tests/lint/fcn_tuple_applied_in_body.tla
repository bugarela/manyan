---- MODULE fcn_tuple_applied_in_body ----
EXTENDS Naturals
F[<<x, y>> \in (0..2) \X (0..2)] == IF x = 0 THEN y ELSE F[x - 1, y]
====
