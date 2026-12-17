---- MODULE RecursiveGen ----
\* States set only through recursive operators, in Init and Next.
EXTENDS Naturals
VARIABLE x
RECURSIVE Start(_), Step(_)
Start(n) == IF n = 0 THEN x = 0 ELSE Start(n - 1)
Step(n) == IF n = 0 THEN x' = x + 1 ELSE Step(n - 1)
Init == Start(2)
Next == (x < 3 /\ Step(2)) \/ (x = 3 /\ UNCHANGED x)
Inv == x <= 3
====
