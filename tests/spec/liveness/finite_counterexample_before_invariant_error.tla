---- MODULE finite_counterexample_before_invariant_error ----
\* As finite_counterexample_before_invariant, before an invariant's error.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == [](~<>(x = 0))
Inv == IF x = 2 THEN <<1>>[2] = 1 ELSE TRUE
====
SPECIFICATION Spec
PROPERTY Prop
INVARIANT Inv
