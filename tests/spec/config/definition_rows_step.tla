---- MODULE definition_rows_step ----
\* As definition_rows, of an action, called and passed.
EXTENDS Integers
VARIABLES x, y
A(a) == FALSE
Do(F(_), v) == F(v)
Init == x = 0 /\ y = 0
Next == \/ x < 3 /\ x' = x + 1 /\ y' = y /\ Do(A, 1)
        \/ y < 2 /\ y' = y + 1 /\ x' = x /\ A(1)
Inv == x + y < 5
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTANT A(1) = TRUE
CHECK_DEADLOCK FALSE
