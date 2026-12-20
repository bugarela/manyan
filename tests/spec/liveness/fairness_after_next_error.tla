---- MODULE fairness_after_next_error ----
\* Both the next-state action and the action of the specification's
\* fairness fail on the initial state: TLC computes the successors
\* first, and reports Next's error.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = CASE x > 5 -> 1
Spec == Init /\ [][Next]_x /\ WF_x(<<{1}, {2}>>[x] = {})
Prop == <>TRUE
====
SPECIFICATION Spec
PROPERTY Prop
