---- MODULE if_branch_initial_error ----
\* TLC negates IF p THEN A ELSE B, (p /\ A) \/ (~p /\ B), as
\* (~p \/ ~A) /\ (p \/ ~B): one of its tableau's initial nodes has the
\* literals of ~A and ~B only, so the ELSE branch is evaluated on the
\* initial state where p holds.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == IF x = 0 THEN <>(x = 2) ELSE <>(<<TRUE>>[x] = TRUE)
====
SPECIFICATION Spec
PROPERTY Prop
