---- MODULE label_in_except_tlc ----
\* As TLC without -strict.
EXTENDS Naturals
VARIABLE x
F(n) == [[a |-> 0] EXCEPT !["a"] = inside :: (n + 1)]
Init == x = [[a |-> 0] EXCEPT !["a"] = (inside :: 1)]
Next == UNCHANGED x
Inv == x.a = 1 /\ F(2)!inside = 3 /\ F(2).a = 3
====
INIT Init
NEXT Next
INVARIANT Inv
