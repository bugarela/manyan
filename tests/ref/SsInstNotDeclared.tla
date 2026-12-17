\* book: §17.5.5 p.330 — expected: rejected; "The q_i must be distinct identifiers declared by NDcl" (D is defined) (ref answers)
---- MODULE SsInstNotDeclared ----
VARIABLE x
I == INSTANCE SsInstNotDeclaredN WITH c <- 1, D <- 2
Init == x = I!D
Next == x' = x
====
