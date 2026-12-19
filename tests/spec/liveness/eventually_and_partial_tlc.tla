---- MODULE eventually_and_partial_tlc ----
\* As TLC without -strict.
\* options: -deadlock
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == (x < 3 /\ x' = x + 1) \/ UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == <>(FALSE /\ Head(<<>>) = 1)
====
SPECIFICATION Spec
PROPERTY Prop
