---- MODULE axiom ----
\* An AXIOM is not evaluated, as TLC: it may be of Nat, or FALSE.
EXTENDS Integers
AXIOM NatInd == \A n \in Nat : n >= 0
AXIOM 1 = 2
ASSUMPTION Fine == 1 = 1
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x < 3
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
