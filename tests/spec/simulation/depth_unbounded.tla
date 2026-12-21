---- MODULE depth_unbounded ----
\* -depth -1 bounds no behavior: TLC keeps none, and prints the error
\* state alone (D-50), as for -depth 2147483647, its Integer.MAX_VALUE.
\* options: -simulate num=1 -depth 2147483647 -seed 1
EXTENDS Naturals, TLC
VARIABLES x, y
Init == x = 0 /\ y = "a"
Next == x' = x + 1 /\ y' = y
Inv == x < 3
ASSUME PrintT(TLCGet("config").depth)
====
INIT Init
NEXT Next
INVARIANT Inv
