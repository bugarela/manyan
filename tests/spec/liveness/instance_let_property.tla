---- MODULE instance_let_property ----
\* An instance's fairness in a LET that primes its variable, as a property, which holds.
EXTENDS Integers
VARIABLE x
I == INSTANCE Inner WITH u <- x
Next == x < 3 /\ x' = x + 1
Spec == x = 0 /\ [][Next]_x /\ WF_x(Next)
Prop == I!Fair
====
SPECIFICATION Spec
PROPERTY Prop
CHECK_DEADLOCK FALSE
