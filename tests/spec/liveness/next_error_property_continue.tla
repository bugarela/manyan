---- MODULE next_error_property_continue ----
\* options: -continue
\* With -continue TLC reports the property's error on the state, then replays
\* Next all the same: its error is the last, and the status 75.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = CHOOSE k \in {1} : FALSE
Spec == Init /\ [][Next]_x
Prop == []<>(1 \div x = 1)
====
SPECIFICATION Spec
PROPERTY Prop
