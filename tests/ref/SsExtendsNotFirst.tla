\* book: §17.5.1 p.328 — expected: rejected; EXTENDS "must be the first" statement (ref answers)
---- MODULE SsExtendsNotFirst ----
VARIABLE x
EXTENDS Naturals
Init == x = 0
Next == x' = x
====
