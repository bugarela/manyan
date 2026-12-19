---- MODULE tuple_bound_function_tlc ----
\* As TLC without -strict.
EXTENDS Naturals, TLC
ASSUME PrintT(\E <<a, b>> \in {[i \in 1..2 |-> i]} : a + b = 3)
ASSUME PrintT(\A <<a, b>> \in {[i \in 1..2 |-> i]} : a + b = 3)
ASSUME PrintT({a + b : <<a, b>> \in {[i \in 1..2 |-> i]}})
ASSUME PrintT(\E c \in {3}, <<a, b>> \in {[i \in 1..2 |-> i]} : a + b = c)
====
CHECK_DEADLOCK FALSE
