---- MODULE PropName ----
\* A property's atom the name of a definition with ENABLED: CanStep.
EXTENDS Naturals
VARIABLE x
Step == x < 2 /\ x' = x + 1
Next == Step \/ (x = 2 /\ x' = 0)
Spec == x = 0 /\ [][Next]_x
CanStep == x < 2 => ENABLED Step
Always == []CanStep
Stuck == []CanStep /\ <>(x = 2)
Never == []CanStep /\ <>[](x = 1)
====
