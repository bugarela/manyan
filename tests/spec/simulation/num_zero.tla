---- MODULE num_zero ----
\* num=0 makes one behavior, as num=-2 does and TLC (D-49): one of 4 steps.
\* options: -simulate num=0 -depth 4 -seed 1
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == PrintT(x) /\ x' = x + 1
====
INIT Init
NEXT Next
