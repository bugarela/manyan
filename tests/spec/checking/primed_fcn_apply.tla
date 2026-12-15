---- MODULE primed_fcn_apply ----
\* SANY's test model PrimedFcnApply: a primed function, applied, is evaluated in the next state.
VARIABLE x, y
Init == x = 0 /\ y = 0
F == [i \in {1} |-> i = x]
NextFN == (x' = 1 /\ F'[1] /\ y' = 1) \/ UNCHANGED <<x, y>>
Inv == y = 0
====
INIT Init
NEXT NextFN
INVARIANT Inv
