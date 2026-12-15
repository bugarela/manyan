---- MODULE FwdSelf ----
VARIABLE y
F(n) == IF n = 0 THEN 0 ELSE F(0)
Init == y = F(1)
Next == y' = y
====
