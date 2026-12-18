---- MODULE lazy_function_value_in_action ----
\* A function constructor applied in an action, its body no action: TLC
\* applies it as a value, an argument outside its domain reported without
\* a location; one whose body is an action it binds (tlx-007 of
\* model-checker-hardening).
VARIABLES x, b
Init == x = 0 /\ b = FALSE
Next == \/ x = 0 /\ [i \in {1} |-> x' = i][1] /\ b' = b
        \/ x = 1 /\ [i \in {1} |-> i = 2][2] /\ x' = 2 /\ b' = b
====
INIT Init
NEXT Next
