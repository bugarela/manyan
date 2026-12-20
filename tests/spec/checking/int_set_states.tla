---- MODULE int_set_states ----
\* Sets of integers are distinct states, however their elements hash
\* (everystate-006).
EXTENDS Integers
VARIABLE x
Init == x \in {{32, 222}, {121, 137}, {1, 4}, {2, 3}}
Next == UNCHANGED x
Inv == x # {121, 137}
====
INIT Init
NEXT Next
INVARIANT Inv
