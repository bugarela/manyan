---- MODULE instance_let_nested ----
\* An instance's fairness in a LET that primes its variable, through two LETs and a quantifier.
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
