\* covers: R34
\* semantics: Apalache gives an unbounded CHOOSE of a tuple of integers no type
---- MODULE R34_unbounded_tuple ----
P == (CHOOSE <<x, y>> : x = 1 /\ y = 2) = <<1, 2>>
====
