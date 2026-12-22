---- MODULE typed_model_values_tlc ----
\* As TLC: a model value named with a letter, _ and more (p_1) is typed by
\* its letter, and compared with a value not a model value, or with a model
\* value of another type, is an error (-strict: unequal, as any other).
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
