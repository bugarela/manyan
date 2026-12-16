---- MODULE state_read_taken_constant ----
\* (FuzzTLA) Naturals' a * b == TRUE gives these definitions the constant
\* level, so they are evaluated as the model starts, without a state: a
\* function or filter that reads x is left to the interpreter there,
\* where its fast form read the missing state and crashed.
EXTENDS Integers
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Apply == [t \in {1} |-> x][1] * x
Filter == {t \in {1} : t = x} * 2
Range == [t \in 1..3 |-> t + x][2] * 3
Inv == Range = 6
====
INIT Init
NEXT Next
INVARIANT Inv
