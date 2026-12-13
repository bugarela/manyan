---- MODULE spec_false_literal ----
\* FALSE written as a conjunct of a specification makes it trivial, as a
\* constant definition does; an expression that is FALSE does not.
VARIABLE x
Init == x = 0
Next == x' = 1
Spec == Init /\ [][Next]_x /\ FALSE
====
SPECIFICATION Spec
