---- MODULE finite_counterexample_before_invariant ----
\* TLC's temporal checks stop at the finite counterexample to [](~<>P) once
\* the initial state is expanded, before the search meets the invariant's
\* violation on a later state.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == [](~<>(x = 0))
Inv == x # 2
====
SPECIFICATION Spec
PROPERTY Prop
INVARIANT Inv
