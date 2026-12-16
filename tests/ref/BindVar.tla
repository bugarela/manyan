---- MODULE BindVar ----
\* A parameter named as a variable declared before it: SANY refuses the
\* module (a variable declared after it, as tlc/test21 has, it does not).
EXTENDS Naturals
VARIABLE x
F(x) == x + 1
Init == x = 0
Next == x' = F(x)
Inv == x < 3
====
