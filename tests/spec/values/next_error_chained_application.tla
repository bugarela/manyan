---- MODULE next_error_chained_application ----
\* A function whose body fails, as the argument of a function, whose result is applied again: TLC
\* cannot fingerprint it, and exits 75.
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = [j \in {<<1>>} |-> <<1>>][[i \in {1} |-> Head(<<>>)]][1]
Spec == Init /\ [][Next]_x
====
SPECIFICATION Spec
