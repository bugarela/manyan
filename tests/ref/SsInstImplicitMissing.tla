\* book: §17.5.5 p.330 — expected: rejected; omitted WITH adds c <- c, and c is not defined in M (ref answers)
---- MODULE SsInstImplicitMissing ----
VARIABLE x
I == INSTANCE SsInstImplicitMissingN
Init == x = 1
Next == x' = x
====
