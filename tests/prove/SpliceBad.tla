---- MODULE SpliceBad ----
\* open: Zeroed
\* A false claim of Splice stays open.
EXTENDS SpliceX, TLAPS
Start == v = 0
THEOREM Zeroed == Init => ~C!Zero
  BY DEF Init, C!Zero, Start, ZeroOf
====
