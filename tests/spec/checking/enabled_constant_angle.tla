---- MODULE enabled_constant_angle ----
\* <<A>>_c of a constant c is FALSE, [A]_c TRUE, under ENABLED and ~ too.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
c == 1
Inv == /\ ENABLED (~(<<TRUE>>_FALSE))
       /\ ENABLED [FALSE]_c
       /\ ~ENABLED <<TRUE>>_c
====
INIT Init
NEXT Next
INVARIANT Inv
