---- MODULE ss_submodule_extended ----
\* book: §17.5.7 p.332 — expected: "A submodule can be used in an instance statement that
\* appears ... in a module that extends the current module": I!D = 5, "No error" (TLC agrees).
EXTENDS P
VARIABLE x
I == INSTANCE S
Init == x = I!D
Next == x' = x
Inv == x = 5
====
INIT Init
NEXT Next
INVARIANT Inv
