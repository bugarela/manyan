\* options: -strict
\* semantics: TLC cannot check the property
\* Past 4096 disjuncts of the normal form the search is another, which takes
\* no action anywhere: the check keeps an error.
---- MODULE too_many_disjuncts ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ SF_x(x' = 0) /\ SF_x(x' = 1) /\ SF_x(x' = 2) /\ SF_x(Next /\ x = 3) /\ SF_x(Next /\ x = 4) /\ SF_x(Next /\ x = 5) /\ SF_x(Next /\ x = 6) /\ SF_x(Next /\ x = 7) /\ SF_x(Next /\ x = 8) /\ SF_x(Next /\ x = 9) /\ SF_x(Next /\ x = 10) /\ SF_x(Next /\ x = 11) /\ SF_x(Next /\ x = 12)
P == <><<x' # x>>_x
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
