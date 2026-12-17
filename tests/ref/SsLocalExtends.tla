\* book: §11.1.1 p.171 — expected: rejected; "local extends Sequences" is "not legal" (ref answers)
---- MODULE SsLocalExtends ----
VARIABLE x
LOCAL EXTENDS Naturals
Init == x = 0
Next == x' = x
====
