---- MODULE action_property_error_stack_continue ----
\* options: -continue
\* With -continue, an action property that fails to evaluate on a value
\* TLC cannot fingerprint: reported again as TLC evaluates it again for its
\* call stack, where the error is TLC's FingerprintException, which it
\* names, then as an error of the step, only the behavior.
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
