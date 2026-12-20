---- MODULE is_finite_set_infinite_fcns ----
\* IsFiniteSet of a set written with two functions over Int is TRUE: its
\* elements are not compared, nor their domains enumerated.
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = {}
Next == x' = {IsFiniteSet({[i \in Int |-> 1], [i \in Nat |-> 2]})}
====
INIT Init
NEXT Next
