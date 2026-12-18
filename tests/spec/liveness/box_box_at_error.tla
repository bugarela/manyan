---- MODULE box_box_at_error ----
\* As box_box_before_error, but P is false first on x = 2, whose expansion
\* fails: TLC reports the error, then adds the state to its tableau, which
\* stops there, printed, and then reports the error again as it replays it.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = <<1, 2>>[x + 1]
Spec == Init /\ [][Next]_x
Prop == [][](x < 2)
====
SPECIFICATION Spec
PROPERTY Prop
