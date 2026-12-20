---- MODULE next_bound_no_initial ----
\* With no initial state the next-state action is never evaluated, nor
\* the bound of its \E, which would fail.
EXTENDS Integers, Sequences
VARIABLE x
Init == x \in {}
Next == \E p \in Head(<<>>) : x' = p
====
INIT Init
NEXT Next
