\* A state-level definition read in a lazy function or a filter while Init
\* assigns the state is the value of that state, not of the one before it.
---- MODULE kept_definition_initial ----
EXTENDS Integers
VARIABLES x, y
Even == x % 2 = 0
Init == /\ x \in 0..2
        /\ y = 0
        /\ [n \in 1..3 |-> Even][x + 1] = TRUE
        /\ {n \in 1..3 : Even} # {}
Next == UNCHANGED <<x, y>>
Never == x # 2
====
INIT Init
NEXT Next
INVARIANT Never
