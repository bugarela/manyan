---- MODULE typed_model_values ----
\* options: -strict
\* semantics: TLC stops comparing a typed model value (p_1) with a value of
\* another type; to TLA+ a model value is unequal to any other value
\* Its invariant holds: no state has 1 for a holder.
EXTENDS Integers
CONSTANTS Procs, Locks, None
VARIABLE holder
Init == holder = [l \in Locks |-> None]
Take(p, l) == holder[l] = None /\ holder' = [holder EXCEPT ![l] = p]
Drop(p, l) == holder[l] = p /\ holder' = [holder EXCEPT ![l] = None]
Next == \E p \in Procs, l \in Locks : Take(p, l) \/ Drop(p, l)
Inv == \A l \in Locks : holder[l] # 1
====
CONSTANTS Procs = {p_1, p_2} Locks = {l_1, l_2} None = None
INIT Init
NEXT Next
INVARIANT Inv
