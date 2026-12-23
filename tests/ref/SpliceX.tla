---- MODULE SpliceX ----
EXTENDS Naturals, SpliceBase
VARIABLE v
C == INSTANCE SpliceCell WITH w <- v
Init == v = ZeroOf
Next == v' = (v + 1) % 3
====
