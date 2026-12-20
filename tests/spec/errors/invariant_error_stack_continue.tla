---- MODULE invariant_error_stack_continue ----
\* options: -continue
\* With -continue, an invariant that fails to evaluate on a value TLC
\* cannot fingerprint: reported again as an error of the step, and not
\* evaluated again for its call stack, as an action property is.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 2 /\ x' = x + 1 /\ UNCHANGED y
Spec == Init /\ [][Next]_<<x, y>>
Inv == <<1, 2>>[x + 2] > 0
====
SPECIFICATION Spec
INVARIANT Inv
