---- MODULE junction_kind_string ----
\* A non-Boolean operand of /\, \/ or => is named by TLC's kind string:
\* a tuple, not a function.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == (<<1>> /\ x = 0) \/ TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
