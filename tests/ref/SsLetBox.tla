\* book: §15.2.4 p.288 — expected: rejected; LET F(P,Q) == P /\ []Q IN F(x = 1, x' = y + 1) is illegal; SANY accepts it, Manyan rejects the property when checking it
---- MODULE SsLetBox ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == UNCHANGED <<x, y>>
P == LET F(A, B) == A /\ []B IN F(x = 1, x' = y + 1)
====
