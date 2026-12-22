---- MODULE next_error_fairness_enabled ----
\* Next fails on x = 0, and so does ENABLED in the property's WF, an error
\* TLC catches: it replays nothing and exits 255.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = <<1, 2>>[x]
Spec == Init /\ [][Next]_x
Prop == WF_x(1)
====
SPECIFICATION Spec
PROPERTY Prop
