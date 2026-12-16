---- MODULE unchanged_changed_enabled ----
\* TLC's warning that a variable was changed while UNCHANGED names it, in
\* ENABLED as in a step: each message once, the first with the -nowarning
\* line, which makes it another message than the second.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x' = 1 /\ UNCHANGED <<x, y>>
Next == y' = 1 - y /\ UNCHANGED x
Inv == ~ENABLED A
====
INIT Init
NEXT Next
INVARIANT Inv
