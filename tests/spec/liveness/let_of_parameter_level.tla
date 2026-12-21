\* A LET's name of a parameter has the level of the argument: not a constant to evaluate at once.
---- MODULE let_of_parameter_level ----
EXTENDS Integers
VARIABLE x
Init == x \in 0..2
Next == x' \in 0..2
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == LET f == x + 1 o(p) == <>((LET h == p IN h) = 9) IN o(f)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
