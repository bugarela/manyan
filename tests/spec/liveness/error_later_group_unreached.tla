---- MODULE error_later_group_unreached ----
\* An error in the second of the property's groups (error models), at a
\* state the first group's behavior graph does not have (x = 2, past
\* [](x < 2)): TLC prints the expressions it was evaluating, as in the
\* first; error_later_group's first group has the state, and it prints none.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Prop == <>(x >= 2) /\ []<>(x < 2 \/ 1 \div (x - x) = 1)
====
INIT Init
NEXT Next
PROPERTY Prop
