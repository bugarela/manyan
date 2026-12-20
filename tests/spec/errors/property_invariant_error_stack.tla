---- MODULE property_invariant_error_stack ----
\* A property []A that fails to evaluate on an initial state, on a value
\* TLC cannot fingerprint: TLC checks the A of []A as an invariant, and its
\* call stack holds that A before A's definition.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 2 /\ x' = x + 1 /\ UNCHANGED y
Spec == Init /\ [][Next]_<<x, y>>
A == <<1, 2>>[x + 3] = 1
Prop == []A
====
SPECIFICATION Spec
PROPERTY Prop
