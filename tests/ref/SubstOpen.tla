---- MODULE SubstOpen ----
EXTENDS Naturals
CONSTANT Big
VARIABLE x
Small == {1, 2}
BigVal == Small \cup {3}
Init == x \in Big
Next == x' \in Big
Inv == x \in 1..3
====
