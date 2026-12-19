---- MODULE property_instance_constant ----
\* options: -strict
\* semantics: I!D and J!D are the properties substituted for c; TLC looks c up without its substitute
\* A property that is an instance's constant is what the instance
\* substitutes for it, a state predicate or a temporal formula.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
I == INSTANCE Formula WITH c <- x \in 0..2
J == INSTANCE Formula WITH c <- []<>(x = 3)
P == I!D
Q == J!D
====
SPECIFICATION Spec
PROPERTY P Q
