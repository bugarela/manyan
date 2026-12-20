---- MODULE book_not_machine_closed ----
\* semantics: Spec's WF_x(x' = 5) no step can meet leaves it no behavior
\* (§16.2.3: ENABLED (x' = 5) is TRUE everywhere), so it satisfies P; TLC
\* checks Init /\ [][Next]_x => []P, ignoring WF, and reports P violated
\* (§14.1 p.230: "you cannot use TLC to check that a non-machine-closed
\* specification satisfies a safety property"). -strict checks P's safety
\* parts with the fairness. As TLC: book_not_machine_closed_tlc.
\* options: -strict
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = 1 - x]_x /\ WF_x(x' = 5)
P == [](x = 0) /\ [][x = 0]_x /\ x = 1
====
SPECIFICATION Spec
PROPERTY P
