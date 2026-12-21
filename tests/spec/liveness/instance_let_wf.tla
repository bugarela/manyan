---- MODULE instance_let_wf ----
\* An instance's fairness in a LET that primes its variable, enabled at x = 4 alone.
EXTENDS Integers
VARIABLE x
I == INSTANCE Inner WITH u <- x
Next == x < 6 /\ x' = x + 1
Spec == x = 0 /\ [][Next]_x /\ I!Fair
Prop == <>(x = 6)
====
SPECIFICATION Spec
PROPERTY Prop
CHECK_DEADLOCK FALSE
