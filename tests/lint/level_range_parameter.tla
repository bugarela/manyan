---- MODULE level_range_parameter ----
\* A parameter that is a bounded variable's range takes an argument of any
\* level, as SANY: the range's own level is checked where it is written.
VARIABLE x
E(p) == \E i \in p : TRUE
F(p) == {i \in p : TRUE}
G(p) == [i \in p |-> 1]
H(p) == CHOOSE i \in p : TRUE
K(p) == \A i \in p : p
L(q) == E(q)
Use == E([](x = 1)) /\ H([](x = 1)) /\ K([](x = 1)) /\ L([](x = 1))
Set == F([](x = 1))
Fcn == G(<>(x = 1))
====
