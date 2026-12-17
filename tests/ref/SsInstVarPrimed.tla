\* book: §17.5.5 p.330 — expected: rejected; a variable q <- e needs e of level 0 or 1, here x'
---- MODULE SsInstVarPrimed ----
VARIABLE x
I == INSTANCE SsInstVarPrimedN WITH u <- x'
Init == x = 0
Next == x' = 0 /\ I!G
====
