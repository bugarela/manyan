---- MODULE SubstVal ----
EXTENDS Naturals
CONSTANT Procs, Big
VARIABLE x
ProcsVal == {"p1", "p2"}
Small == {1, 2}
BigVal == Small \cup {3}
Init == x \in Procs
Next == x' \in Procs
Inv == x \in ProcsVal /\ 3 \in Big
One == x = "p1"
====
