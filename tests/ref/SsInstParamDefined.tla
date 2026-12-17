\* book: §17.5.5 p.330 — expected: rejected; "Neither I nor ... the definition parameters p_i may be defined or declared in CC" (ref answers)
---- MODULE SsInstParamDefined ----
VARIABLE x
p == 3
I(p) == INSTANCE SsInstParamDefinedN WITH c <- p
Init == x = I(1)!D
Next == x' = x
====
