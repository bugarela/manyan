---- MODULE fairness_any_form ----
\* Fairness written as any temporal formula, not only WF, SF, [], <>
\* and ~>: here a disjunction, which lets the behavior stay at 0, so P
\* is violated, as TLC finds (Specular D-18: TLC cannot handle the
\* fairness condition, it said).
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
B == x = 1 /\ x' = 2
Spec == Init /\ [][Next]_x /\ ([]<><<B>>_x \/ <>[](x = 0)) /\ ~[](x = 1)
P == []<>(x = 2)
====
SPECIFICATION Spec
PROPERTY P
