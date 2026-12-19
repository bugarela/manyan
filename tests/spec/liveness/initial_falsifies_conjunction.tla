---- MODULE initial_falsifies_conjunction ----
\* model-checker-hardening manyan-030: the initial state makes Prop false,
\* which TLC's tableau finds after expanding it, before evaluating Prop in
\* the later states, where it fails. A conjunction TLC checks on the initial
\* state itself, as an invariant.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == x = 1 /\ [](x = 0 \/ <<1>>[x] = 1)
====
SPECIFICATION Spec
PROPERTY Prop
