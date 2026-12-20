---- MODULE wf_never_enabled_subscript ----
\* WF_v(A) with A never enabled holds: TLC never evaluates v, which would
\* fail.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == WF_(<<10, 20>>[x + 3])(FALSE)
====
SPECIFICATION Spec
PROPERTY Prop
