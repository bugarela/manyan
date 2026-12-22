---- MODULE typed_model_values_types_tlc ----
\* As TLC: model values of two types compared, here as a process is sought
\* in the set of locks, is an error.
CONSTANTS Procs, Locks, None
VARIABLE holder
Init == holder = [l \in Locks |-> None]
Next == \E p \in Procs, l \in Locks : holder[l] = None /\ holder' = [holder EXCEPT ![l] = p]
Inv == \A l \in Locks : holder[l] \notin Locks
====
CONSTANTS Procs = {p_1, p_2} Locks = {l_1, l_2} None = None
INIT Init
NEXT Next
INVARIANT Inv
