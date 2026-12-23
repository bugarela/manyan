---- MODULE view_regenerate_memory ----
\* Under a VIEW, the temporal check generates each state's successors again
\* to find its real steps. What that keeps of each (here a set of 5,000
\* numbers, Big, built from l) is dropped after it: it was kept for every
\* state, past 1 GB for 3,000, as etcd/raft's trace validation (#167).
EXTENDS Naturals, TLC, FiniteSets
VARIABLE l
Big == {l + i : i \in 1..5000}
Init == l = 0
Next == \E k \in 1..3 : l < 3000 /\ Cardinality(Big) > k /\ l' = l + 1
Spec == Init /\ [][Next]_l
View == l
Prop == [](l <= 3000 => [](TLCGet("queue") >= 0 \/ l > 3000))
====
SPECIFICATION Spec
PROPERTY Prop
VIEW View
CHECK_DEADLOCK FALSE
