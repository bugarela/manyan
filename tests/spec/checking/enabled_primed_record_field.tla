---- MODULE enabled_primed_record_field ----
\* A primed record that holds a function constructor of a variable, of
\* which another field is selected: the constructor is never evaluated.
\* options: -deadlock
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 2 /\ x' = x + 1 /\ y' = y
Inv == ENABLED ([a |-> [t \in {1} |-> x], b |-> 1]'["b"] = 1)
====
INIT Init
NEXT Next
INVARIANT Inv
