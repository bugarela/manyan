---- MODULE lazy_function_equals_itself ----
\* options: -strict
\* semantics: a value equals itself, whatever is in it; TLC computes it.
\* (manyan-039) So a lazy function is computed as it is compared with itself.
EXTENDS Integers
VARIABLE x

F == [i \in {1} |-> CASE 1 > 2 -> 1]
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
Inv == LET S == {{F}} IN (IF S = S THEN <<TRUE>> ELSE <<FALSE>>)[1]
====
SPECIFICATION Spec
INVARIANT Inv
