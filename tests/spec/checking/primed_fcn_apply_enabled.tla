---- MODULE primed_fcn_apply_enabled ----
\* SANY's test model PrimedFcnApplyEn: as PrimedFcnApply, within ENABLED.
VARIABLE x
Init == x = 0
F == [i \in {1} |-> i = x]
Next == (ENABLED (x' = 1 /\ F'[1]) /\ x' = 1) \/ UNCHANGED x
Inv == x = 0
====
INIT Init
NEXT Next
INVARIANT Inv
