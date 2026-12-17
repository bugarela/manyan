\* book: §17.2 p.322 — expected: rejected; "a transition-level expression is not a temporal-level expression"
---- MODULE SsActAndTemporal ----
VARIABLE x
Init == x = 0
Next == x' = x
P == (x' = x) /\ [](x = 0)
====
