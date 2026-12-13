---- MODULE PropOut ----
\* A property not proved names the part not of the fragment: a function on
\* Nat, kept unevaluated.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
Square == [][[i \in Nat |-> i * i][x] <= 1]_x
Bit == [](x \in {0, 1})
====
