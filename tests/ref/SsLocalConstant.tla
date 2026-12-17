\* book: §11.1.1 p.171 — expected: rejected; "local constant N" is "not legal" (ref answers)
---- MODULE SsLocalConstant ----
VARIABLE x
LOCAL CONSTANT N
Init == x = 0
Next == x' = x
====
