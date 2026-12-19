---- MODULE label_in_except ----
\* options: -strict
\* semantics: SANY says labels inside EXCEPT are not yet implemented; TLA+
\* allows them, and a label does not change the value it names (#131)
\* (sany-002) A label on an EXCEPT clause's value, which F(n)!inside names.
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
