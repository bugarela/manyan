---- MODULE next_error_fairness_subscript ----
\* Next fails on x = 0, and so does the subscript of the property's SF, in
\* a value TLC does not catch there: it replays Next and exits 75.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = <<1, 2>>[x]
Spec == Init /\ [][Next]_x
Prop == SF_(<<1, 2>>[x])(x' > 5)
====
SPECIFICATION Spec
PROPERTY Prop
