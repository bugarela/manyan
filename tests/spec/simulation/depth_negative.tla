---- MODULE depth_negative ----
\* A negative -depth but -1 is as 0, as TLC has it (D-48).
\* options: -simulate num=3 -depth -2 -seed 1
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 1
ASSUME PrintT(TLCGet("config").depth)
====
INIT Init
NEXT Next
INVARIANT Inv
