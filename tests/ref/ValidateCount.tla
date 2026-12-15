---- MODULE ValidateCount ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = "a"
Next == x < 3 /\ x' = x + 1 /\ y' \in {"a", "b"}
Spec == Init /\ [][Next]_<<x, y>>
====
