---- MODULE constant_under_equiv ----
\* TLC's tableau splits /\, \/, ~, => and IF and evaluates their constant
\* parts as it starts, but not those of <=>: with no initial state, the
\* error in 1 \div 0 is never met.
EXTENDS Integers
VARIABLE x
Init == x \in {}
Next == x' = x + 1
Spec == Init /\ [][Next]_x
Prop == ((1 \div 0 = 1) <=> (x = 0)) ~> FALSE
====
SPECIFICATION Spec
PROPERTY Prop
