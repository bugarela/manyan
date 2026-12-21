---- MODULE strict_fair_constraint_state ----
\* With -strict too, a fair specification's state predicate under a constraint is checked on what is found:
\* the constraint leaves no fair behavior.
\* options: -strict
EXTENDS Naturals
VARIABLE x
Next == x' = x + 1
Spec == x = 0 /\ [][Next]_x /\ WF_x(Next)
Small == x < 5
Step == x' < 5
P == x = 1
====
SPECIFICATION Spec
CONSTRAINT Small
PROPERTY P
CHECK_DEADLOCK FALSE
