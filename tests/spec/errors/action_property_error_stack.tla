---- MODULE action_property_error_stack ----
\* An action property that fails to evaluate on a step, on a value TLC
\* cannot fingerprint: the expressions it was evaluating, from TLC's
\* evaluation of it again (irontla-012, tla-rs-005 and ttla-013 of
\* model-checker-hardening).
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 2 /\ x' = x + 1 /\ UNCHANGED y
Spec == Init /\ [][Next]_<<x, y>>
A == <<1, 2>>[x + 3] = 1
Prop == [][A]_y
====
SPECIFICATION Spec
PROPERTY Prop
