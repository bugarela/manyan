---- MODULE strict_ee_violated_tlc ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
P == \EE h : h = 0 /\ [](x = 2 => h = 0) /\ [][h' = 1 /\ x' # x]_<<h, x>>
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
