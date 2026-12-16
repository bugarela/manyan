---- MODULE label_temporal ----
\* A labeled part with <> is one temporal formula, checked whole.
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
Prop == lbl :: (x = 1 /\ <>(x = 0))
====
SPECIFICATION Spec
PROPERTY Prop
