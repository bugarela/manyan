---- MODULE bounds_empty_first_action ----
\* options: -strict
\* semantics: TLC evaluates each bound's set before it binds any, and reports the second set's error
\* As bounds_empty_first_exists and _forall, in an action: neither binds anything, whatever S is.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x < 2 /\ x' = x + 1
        \/ \E a \in {}, b \in <<1, 2>>[x + 3] : x' = a + b
        \/ x = 2 /\ x' = 0 /\ \A a \in {}, b \in <<1, 2>>[x + 3] : x' = a + b
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
