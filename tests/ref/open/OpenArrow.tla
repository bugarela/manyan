---- MODULE OpenArrow ----
EXTENDS Naturals, Sequences
VARIABLES x, e, m
\* x counts 0, 1, 2; e and m are the environment's and the machine's "good" bits
Init == x = 0 /\ e = TRUE /\ m = TRUE
Next == x' = (x + 1) % 3 /\ e' = (x' # 2) /\ m' = (x' # 2)
Spec == Init /\ [][Next]_<<x, e, m>>
Fair == Spec /\ WF_<<x, e, m>>(Next)
M == m = TRUE /\ [](m = TRUE)
E == [](e = TRUE)
X0 == x = 0
X1 == x = 1
No == x = 0 /\ x = 1
Both == E -+-> M
Same == X0 -+-> X0
Bad == X0 -+-> X1
Bad1 == X1 -+-> X1
Vac == No -+-> (x = 5)
Step == [][x' = x + 1]_x
Lag == [](x < 2) -+-> Step
Short == [](x < 1) -+-> [](x < 1)
Longer == [](x < 2) -+-> [](x < 1)
Live == <>(x = 2) -+-> [](x < 9)
\* atoms with no value at x = 2, in F (G failing after) and in G
Partly == [](x < 2 \/ <<>>[1] = x)
NoValF == Partly -+-> [][x' # 0]_x
NoValG == [](x < 9) -+-> Partly
====
