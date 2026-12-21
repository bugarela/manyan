\* A state-level definition read in a primed filter is read in the next
\* state each one the action assigns, not in one assigned before it.
---- MODULE kept_definition_primed ----
EXTENDS Integers
VARIABLES x, y
Even == x % 2 = 0
Init == x = 0 /\ y = 0
Next == y = 0 /\ x' \in 0..2 /\ {n \in 1..3 : Even}' # {} /\ y' = 1
Safe == x # 2
====
INIT Init
NEXT Next
INVARIANT Safe
CHECK_DEADLOCK FALSE
