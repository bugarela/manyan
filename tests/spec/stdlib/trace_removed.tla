---- MODULE trace_removed ----
\* TLCExt has no Trace: TLC removed it (3ebc60ced, 2026-12-12), a history
\* variable being the way to name a behavior's states.
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x = 0 \/ PrintT(Trace[1])
====
INIT Init
NEXT Next
INVARIANT Inv
