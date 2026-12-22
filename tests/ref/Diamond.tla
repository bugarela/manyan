---- MODULE Diamond ----
\* A module reached twice: DiamondA and DiamondB both extend DiamondC.
EXTENDS DiamondA, DiamondB
VARIABLE x
Init == x = Low
Next == x < High + Double(Low) /\ x' = x + 1
Spec == Init /\ [][Next]_x
Bounded == x <= High + Double(Low)
====
