---- MODULE next_error_fairness_successor ----
\* The property fails on the step to the successor found before Next's
\* error, which TLC evaluates too: it exits 255.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 \/ x' = <<1, 2>>[x]
Spec == Init /\ [][Next]_x
Prop == WF_x(x' = 1 /\ 1 \div 0 = 1)
====
SPECIFICATION Spec
PROPERTY Prop
