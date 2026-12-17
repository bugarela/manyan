\* book: §17.2 p.322 — expected: rejected; "(x' + y)' is not syntactically well-formed": ' applies only to a state function
---- MODULE SsDoublePrime ----
EXTENDS Integers
VARIABLES x, y
Primed(e) == e'
Init == x = 0 /\ y = 0
Next == x' = Primed(x' + y) /\ UNCHANGED y
====
