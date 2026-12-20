---- MODULE always_wf_invariant_first ----
\* The action of [](WF_v(A)) fails to evaluate, but TLC checks each
\* state's invariants first, and the initial state violates one.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x = 1
Prop == [](WF_x(CASE FALSE -> TRUE))
====
SPECIFICATION Spec
INVARIANT Inv
PROPERTY Prop
