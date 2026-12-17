---- MODULE book_subscript_state_function ----
\* book: §16.2.4 p.314 "WF_e(A) == []<>~(ENABLED <<A>>_e) \/ []<><<A>>_e",
\* e any state function — expected Temporal property Reach2 violated: no
\* Next step changes x % 2, so <<Next>>_(x % 2) is never enabled and the
\* fairness asks nothing (with WF_x(Next) Reach2 holds).
EXTENDS Naturals
VARIABLE x
Next == x' = (x + 2) % 4
Spec == x = 0 /\ [][Next]_x /\ WF_(x % 2)(Next)
Reach2 == <>(x = 2)
====
SPECIFICATION Spec
PROPERTY Reach2
