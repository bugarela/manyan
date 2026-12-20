---- MODULE if_condition_error_folded ----
\* IF c THEN <>FALSE ELSE FALSE is FALSE whatever c is, but TLC
\* evaluates c on each state, and fails there.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
Prop == (IF <<1>>[x] = 1 THEN <>FALSE ELSE FALSE) ~> FALSE
====
SPECIFICATION Spec
PROPERTY Prop
