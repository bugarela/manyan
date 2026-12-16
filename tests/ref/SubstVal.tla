---- MODULE SubstVal ----
CONSTANT Procs
VARIABLE x
ProcsVal == {"p1", "p2"}
Init == x \in Procs
Next == x' \in Procs
Inv == x \in ProcsVal
One == x = "p1"
====
