---- MODULE bounds_empty_first_invariant ----
\* options: -strict
\* semantics: TLC evaluates each bound's set before it binds any, and reports the second set's error
\* As bounds_empty_first_forall, in an invariant checked on each state.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == /\ \A a \in {}, b \in <<1, 2>>[x + 3] : FALSE
       /\ ~\E a \in {}, b \in <<1, 2>>[x + 3] : TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
