---- MODULE property_forall_stateless_bound ----
\* TLC splits a property \A q \in S : P into a part for each q whenever S
\* evaluates without a state, whatever its level: here each part is FALSE.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == \A q \in {IF FALSE THEN x ELSE 1} : FALSE
====
SPECIFICATION Spec
PROPERTY Prop
