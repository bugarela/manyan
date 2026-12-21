\* ENABLED of a fairness condition is asked at the state's own level: <<0, 0>> has no step at level 1.
---- MODULE fairness_level ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x \in 0..1 /\ y \in 0..1
Next == x' \in 0..2 /\ y' = (x + y) % 3 /\ TLCGet("level") + x + y > 1
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
P == []<>(y # 0)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
