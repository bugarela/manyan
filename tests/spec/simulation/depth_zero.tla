---- MODULE depth_zero ----
\* -depth 0 is behaviors of the initial state alone, as TLC makes them
\* (D-48); TLCGet("config").depth says 0.
\* options: -simulate num=3 -depth 0 -seed 1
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
