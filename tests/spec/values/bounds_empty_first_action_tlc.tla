---- MODULE bounds_empty_first_action_tlc ----
\* As TLC without -strict: an action's \E and \A evaluate every bound's
\* set before they bind any, compiled too, so the second set's error is
\* reported though the first is empty.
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
