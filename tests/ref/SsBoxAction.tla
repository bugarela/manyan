\* book: §15.2.4 p.288 / §17.2 p.322 — expected: rejected; [](x' = x + 1) is not a legal formula
---- MODULE SsBoxAction ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x
P == [](x' = x + 1)
====
