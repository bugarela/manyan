---- MODULE depth_unbounded_deadlock ----
\* -depth -1: a deadlock, its state alone (D-50).
\* options: -simulate num=1 -depth -1 -seed 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
INIT Init
NEXT Next
