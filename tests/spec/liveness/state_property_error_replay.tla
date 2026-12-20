---- MODULE state_property_error_replay ----
\* A property that is a state predicate and fails to evaluate on the
\* initial state: TLC replays Init, checking it again there, so its call
\* stack begins at Init.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == <<TRUE>>[x] /\ []TRUE
====
SPECIFICATION Spec
PROPERTY Prop
