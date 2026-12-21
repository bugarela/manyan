\* A LET's name of a recursive call on another: both are the next state's where primed.
---- MODULE let_reads_argument ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
RECURSIVE Sum(_)
Sum(n) == IF n = 0 THEN 0 ELSE n + Sum(n - 1)
Next == /\ x < 3 /\ x' = x + 1
        /\ LET z == x + 1
               w == Sum(z)
           IN z > 0 /\ w > 0 /\ y' = w'
Inv == y < 10
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
