\* book: §17.5.5 p.330, §17.8 p.334 — expected: rejected; a nonconstant N cannot have constant c <- variable x ([][c' = c]_c would become [][x' = x]_x) (ref answers "property P violated")
---- MODULE SsInstConstVar ----
EXTENDS Integers
VARIABLE x
I == INSTANCE SsInstConstVarN WITH c <- x, u <- x
Init == x = 0
Next == x' = 1 - x
P == I!F
====
