---- MODULE spec_instance_constant ----
\* options: -strict
\* semantics: I!D is c, which is WF_x(Next) here; TLC looks c up without its substitute
\* A conjunct of the specification that is an instance's constant is what
\* the instance substitutes for it: here the fairness that makes x reach 1.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
I == INSTANCE Formula WITH c <- WF_x(Next)
Spec == Init /\ [][Next]_x /\ I!D
Live == []<>(x = 1)
====
SPECIFICATION Spec
PROPERTY Live
