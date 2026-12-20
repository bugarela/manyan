---- MODULE counter_example_lasso_step_tlc ----
\* options: -simulate num=1 -depth 23 -seed 874
\* As TLC without -strict: its simulator prints the behavior's first states,
\* as many as the lasso has (StateTraceResolver), so the cycle it prints
\* goes back from s = 3 to s = 2, a step Next does not allow.
VARIABLE s
Succ == <<{2, 3}, {1, 3}, {1}>>
Init == s = 2
Next == s' \in Succ[s]
Spec == Init /\ [][Next]_s
P == <>[][s' \in {1, 2}]_s
====
SPECIFICATION Spec
PROPERTY P
