---- MODULE error_later_group_unreached_fingerprint ----
\* A tuple's error in the second of the property's groups (error models),
\* at a state the first group's behavior graph does not have: TLC reports
\* only the behavior, as a value it cannot fingerprint, as in the first.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Prop == <>(x >= 2) /\ []<>(x < 2 \/ <<1>>[x] = 1)
====
INIT Init
NEXT Next
PROPERTY Prop
