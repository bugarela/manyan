---- MODULE SpliceX ----
EXTENDS Naturals, SpliceBase
CONSTANT K
VARIABLE v
ASSUME KZero == K = 0
C == INSTANCE SpliceCell WITH w <- v
Init == v = ZeroOf
Next == v' = v
====
