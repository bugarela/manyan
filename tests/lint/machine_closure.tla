\* options: -strict
\* semantics: SANY does not judge machine closure
---- MODULE machine_closure ----
EXTENDS Naturals
CONSTANT Proc
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
A == x' = x + 1 /\ y' = y
B(p) == y' = p /\ x' = x
Next == A \/ \E p \in Proc : B(p)
Safety == Init /\ [][Next]_vars
Reset == x' = 0 /\ y' = 0
Fair == Safety /\ WF_vars(Reset)
Part == Safety /\ WF_vars(x' = x + 1)
Under == Safety /\ \A p \in Proc : SF_vars(B(p) \/ Reset)
Eventually == Safety /\ <>(x = 3)
Recurs == Init /\ [][Next]_vars /\ []<>(x = 3) /\ (x = 0 ~> y = 1)
Either == Safety /\ (WF_vars(A) \/ SF_vars(A))
Progress == <>[](x > 2)
Named == Safety /\ Progress
\* safety conjuncts are not liveness
Fine == Safety /\ [](x >= 0) /\ WF_vars(A)
====
