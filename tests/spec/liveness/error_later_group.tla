---- MODULE error_later_group ----
\* An error in the second of the property's groups (error models): TLC
\* prints no expressions it was evaluating.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Prop == <>(x = 9) /\ []<>(x < 2 \/ 1 \div (x - x) = 1)
====
INIT Init
NEXT Next
PROPERTY Prop
