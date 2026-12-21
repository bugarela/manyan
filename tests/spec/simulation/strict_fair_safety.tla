---- MODULE strict_fair_safety ----
\* With -strict too, a fair specification's []P is checked on each state a simulation finds.
\* options: -strict -simulate num=1 -depth 5 -seed 1
EXTENDS Naturals
VARIABLE x
Next == x' = x + 1
Spec == x = 0 /\ [][Next]_x /\ WF_x(Next)
Small == x < 5
Step == x' < 5
P == [](x < 3)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
