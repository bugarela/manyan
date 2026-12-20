---- MODULE invariant_error_then_finite_counterexample ----
\* An invariant that fails to evaluate on a successor of the initial
\* state: TLC reports it, then adds the initial state to its temporal
\* checks, which stop at the finite counterexample to [](~<>(x = 0)).
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == [](~<>(x = 0))
Inv == IF x = 1 THEN <<1>>[2] = 1 ELSE TRUE
====
SPECIFICATION Spec
PROPERTY Prop
INVARIANT Inv
