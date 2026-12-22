---- MODULE action_label_unwrapped ----
\* A step's action label gives its arguments on one line, as TLC's
\* Value.toString, where Manyan wrapped them at 80 columns (tla-py).
EXTENDS Integers
VARIABLE x
A(r, s) == x' = x + 1 /\ r.a > 0 /\ s # {}
Init == x = 0
Next == \E r \in {[a |-> 1, bbbbbbbbbbbbbbbbbbbb |-> <<1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14>>, c |-> {"one", "two", "three"}]}, s \in {{n \in 1..20 : n > 3}, SUBSET {1, 2}} : A(r, s)
Inv == x < 2
====
INIT Init
NEXT Next
INVARIANT Inv
