---- MODULE instance_let_step ----
\* An instance's fairness of an action its LET names.
EXTENDS Integers
VARIABLE x
I == INSTANCE Inner WITH u <- x
Spec == x = 0 /\ [][x < 6 /\ x' = x + 1]_x /\ I!Fair
Prop == <>(x = 6)
Applied == I!Applied
====
SPECIFICATION Spec
PROPERTIES Prop Applied
CHECK_DEADLOCK FALSE
