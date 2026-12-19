---- MODULE subscript_through_instances ----
\* A subscript that names a variable through two instances, I!J!w, which
\* is y: TLC finds it, binding each substitution where it is written, and
\* warns of no variable.
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE SubMid WITH z <- y
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 2 /\ y' = 1 - y
Spec == Init /\ [][Next]_<<x, I!J!w>>
====
SPECIFICATION Spec
