---- MODULE Diamond ----
\* open:
\* A module reached twice: DiamondA and DiamondB both extend DiamondC, whose
\* definitions the goals have once.
EXTENDS DiamondA, DiamondB, TLAPS
THEOREM Sides == Low = Two + 1 /\ High = Double(Two)
  BY DEF Low, High
====
