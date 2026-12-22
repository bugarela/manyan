---- MODULE lazy_function_applied_fold ----
\* options: -strict
\* semantics: a value equals itself, whatever is in it; TLC computes it.
\* (manyan-039) Applying the result of a recursive operator keeps functions
\* lazy; comparing a set with itself still computes those in it, as TLC.
EXTENDS Integers
VARIABLE x
RECURSIVE Fold(_, _)
Fold(v, S) == IF S = {} THEN v ELSE Fold(v, S \ {CHOOSE y \in S : TRUE})
F == [i \in {1} |-> CASE 1 > 2 -> 1]
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
Inv == Fold(<<TRUE>>, {{F}})[1]
====
SPECIFICATION Spec
INVARIANT Inv
