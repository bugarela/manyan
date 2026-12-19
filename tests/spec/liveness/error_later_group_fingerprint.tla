---- MODULE error_later_group_fingerprint ----
\* A tuple's error in the second of the property's groups (error models):
\* TLC reports it, as an exception, where in the first it reports only the
\* behavior, as a value it cannot fingerprint.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Prop == IF x = 0 THEN <>(x = 9) /\ [](x < 2 \/ <<1>>[x] = 1) ELSE FALSE
====
INIT Init
NEXT Next
PROPERTY Prop
