\* covers: R50
---- MODULE R50_resolved ----
\* @type: Seq(a) => a;
P(f) == f[1]
Q(f) == f[1] = 2 /\ f = [x \in {1} |-> x]
====
