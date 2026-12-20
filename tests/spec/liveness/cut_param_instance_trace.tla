---- MODULE cut_param_instance_trace ----
\* An invariant violated where a property through an instance with a
\* parameter is checked: its temporal checks, run as the search stops,
\* evaluate in an arena of their own, so the successor reported is the
\* one found (fuzz-model seed 25; e4283e46 lost it).
EXTENDS Naturals
VARIABLE s
I(k) == INSTANCE SubL WITH v <- s
P == I(1)!P
Succ == <<{4}, {1, 4}, {1, 2, 3, 4}, {2}>>
Init == s \in {1}
Next == s' \in Succ[s]
Spec == Init /\ [][Next]_<<s>>
Inv == s \in {1, 4}
====
SPECIFICATION Spec
PROPERTY P
INVARIANT Inv
CHECK_DEADLOCK FALSE
