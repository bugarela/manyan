---- MODULE definition_rows ----
\* The configuration's rows for a definition: D(x) is its own row's value.
EXTENDS Integers
VARIABLE x
D(a) == 0
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x > 0 => D(x) = D(1)
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTANTS
  D(0) = 0
  D(1) = 5
  D(2) = 6
  D(3) = 7
CHECK_DEADLOCK FALSE
