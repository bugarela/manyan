\* book: §17.2 p.323 — expected: rejected; WF_(x')(Next) would prime x' again
---- MODULE SsWfPrimed ----
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x /\ WF_(x')(Next)
====
