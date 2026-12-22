\* As TLC: while_initial without -strict.
---- MODULE while_initial_tlc ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
P == (x = 0) -+-> (x = 1)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
