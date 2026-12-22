---- MODULE DiamondBad ----
\* open: Sides
\* A false claim of the two sides of a diamond stays open.
EXTENDS DiamondA, DiamondB, TLAPS
THEOREM Sides == Low = Two + 2 /\ High = Double(Two)
  BY DEF Low, High
====
