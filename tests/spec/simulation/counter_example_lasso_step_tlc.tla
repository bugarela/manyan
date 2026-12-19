---- MODULE counter_example_lasso_step_tlc ----
\* As TLC without -strict: the simulation's lasso is TLC's.
\* options: -simulate num=1 -depth 23 -seed 874
VARIABLE s
Succ == <<{2, 3}, {1, 3}, {1}>>
Init == s = 2
Next == s' \in Succ[s]
Spec == Init /\ [][Next]_s
P == <>[][s' \in {1, 2}]_s
====
SPECIFICATION Spec
PROPERTY P
