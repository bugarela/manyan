---- MODULE tuple_bound_function ----
\* options: -strict
\* A tuple of names bound in \E, \A and {e : x \in S} to a function on 1..n
\* (ValueSemanticsCases' *TupleFcn, TLC 1.8.0 at 5e4bb0c).
\* semantics: [i \in 1..2 |-> i] is <<1, 2>>, so <<a, b>> binds a to 1
\* and b to 2, as TLC binds them in a filter; in a quantifier or a set's
\* map TLC fails ("Argument mismatch in operator application").
EXTENDS Naturals, TLC
ASSUME PrintT(\E <<a, b>> \in {[i \in 1..2 |-> i]} : a + b = 3)
ASSUME PrintT(\A <<a, b>> \in {[i \in 1..2 |-> i]} : a + b = 3)
ASSUME PrintT({a + b : <<a, b>> \in {[i \in 1..2 |-> i]}})
ASSUME PrintT(\E c \in {3}, <<a, b>> \in {[i \in 1..2 |-> i]} : a + b = c)
====
CHECK_DEADLOCK FALSE
