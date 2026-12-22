---- MODULE OpenCycle ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x'=(x+1)%3]_x
P == (x = 0) -+-> (x = 1)
====
