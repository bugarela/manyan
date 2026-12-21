---- MODULE num_at_least_one ----
\* num=0 and num=-2 make one behavior, as TLC does (D-49): one of 4 steps.
\* options: -simulate num=-2 -depth 4 -seed 1
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == PrintT(x) /\ x' = x + 1
====
INIT Init
NEXT Next
