---- MODULE bounds_empty_first_forall ----
\* options: -strict
\* semantics: TLC evaluates each bound's set before it binds any, and reports the second set's error
\* \A a \in {}, b \in S : P is TRUE whatever S is, as its definition by \A or \E of a \in {}
\* says: the first set is empty, so no binding needs S.
EXTENDS Naturals
VARIABLE x
Init == x = 0 /\ \A a \in {}, b \in [i \in {1} |-> {2}][3] : FALSE
Next == x' = x
====
INIT Init
NEXT Next
