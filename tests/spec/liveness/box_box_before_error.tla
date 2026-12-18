---- MODULE box_box_before_error ----
\* [][]P goes to TLC's tableau, which stops at a finite counterexample once
\* it has the state where P is false, x = 1, expanded: before the error
\* expanding the next one, x = 2 (model-checker-hardening manyan-028).
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = <<1, 2>>[x + 1]
Spec == Init /\ [][Next]_x
Prop == [][](x < 1)
====
SPECIFICATION Spec
PROPERTY Prop
