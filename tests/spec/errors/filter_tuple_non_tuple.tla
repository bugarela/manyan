---- MODULE filter_tuple_non_tuple ----
\* Regression for #35: a tuple-pattern filter {<<u, v>> \in S : P} over records.
\* semantics: a record is a function whose domain is not 1..2, so it is no
\* pair, and {<<u, v>> \in S : P} leaves it out (Specifying Systems 16.1.6:
\* {y \in S : \E u, v : y = <<u, v>> /\ P}); TLC fails ("Attempted to check
\* if the value ... is an element of a set of 2-tuples").
VARIABLE x
Init == x = ([a |-> 1, b |-> 2] \in {<<u, v>> \in [a : {1}, b : {2}] : u = 1})
Next == UNCHANGED x
====
INIT Init
NEXT Next
