---- MODULE book_even_spec ----
\* book: §14.3.5 p.247 EvenSpec: with a constraint, "TLC will therefore not
\* report an error" for <>(x = 1) — expected No error (TLC's documented
\* limit: behaviors end stuttering at the constraint's edge, where WF fails).
EXTENDS Naturals
VARIABLE x
EvenSpec == (x = 0) /\ [][x' = x + 2]_x /\ WF_x(x' = x + 2)
P == <>(x = 1)
Bound == x < 6
====
SPECIFICATION EvenSpec
CONSTRAINT Bound
PROPERTY P
