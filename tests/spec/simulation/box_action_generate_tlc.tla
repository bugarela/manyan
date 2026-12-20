---- MODULE box_action_generate_tlc ----
\* options: -generate num=3 -depth 15 -seed 642
\* As TLC without -strict: the lasso printed is the behavior's first
\* states, which violate no property, so the header names none.
\* The negation of <>[][A]_s is []<><<~A>>_s: the counterexample's cycle
\* takes a step that is not A, it cannot stutter where one could start.
VARIABLE s
Succ == <<{2, 3}, {1, 3}, {1}>>
Init == s = 2
Next == s' \in Succ[s]
Spec == Init /\ [][Next]_s
P == <>[][s' \in {1, 2}]_s
====
SPECIFICATION Spec
PROPERTY P
