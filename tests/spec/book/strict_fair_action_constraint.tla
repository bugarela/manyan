---- MODULE strict_fair_action_constraint ----
\* With -strict too, a fair specification's [][A]_v under a constraint is checked on what is found:
\* the constraint leaves no fair behavior.
\* options: -strict
EXTENDS Naturals
VARIABLE x
Next == x' = x + 1
Spec == x = 0 /\ [][Next]_x /\ WF_x(Next)
Small == x < 5
Step == x' < 5
P == <>(x > 0) /\ [][x' # 3]_x
====
SPECIFICATION Spec
ACTION_CONSTRAINT Step
PROPERTY P
CHECK_DEADLOCK FALSE
