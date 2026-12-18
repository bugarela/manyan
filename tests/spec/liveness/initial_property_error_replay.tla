---- MODULE initial_property_error_replay ----
\* A temporal property's predicate that fails to evaluate on an initial
\* state: TLC replays Init, evaluating it on each other initial state,
\* where it fails again (everystate-005 and ttla-005 of
\* model-checker-hardening).
EXTENDS Integers
VARIABLE x
Init == x \in {0, 10}
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
P == <<1>>[x] = 1
Prop == <>(P ~> FALSE)
====
SPECIFICATION Spec
PROPERTY Prop
