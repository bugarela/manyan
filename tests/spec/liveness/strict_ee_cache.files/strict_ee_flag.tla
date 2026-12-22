---- MODULE strict_ee_flag ----
EXTENDS Naturals
VARIABLES x, c
Full == c = 1
Inv == c \in 0..1
Twice == c + c
F == [n \in 0..1 |-> n + c]
Init == c \in 0..1
Next == /\ IF Full THEN c' = 0 ELSE c' = 1
        /\ x' # x
        /\ Twice' = 2 * c'
        /\ F'[0] = c'
Spec == Init /\ [][Next]_<<x, c>> /\ []Inv /\ [](Twice = F[0] + F[1] - 1)
====
