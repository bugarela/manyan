---- MODULE initial_falsifies_eventually ----
\* model-checker-hardening manyan-030: the initial state makes Prop false,
\* which TLC's tableau finds after expanding it, before evaluating Prop in
\* the later states, where it fails: here as it expands the initial state.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == IF x = 1 THEN <>(x > 0 /\ <<>>[x] = 1) ELSE FALSE
====
SPECIFICATION Spec
PROPERTY Prop
