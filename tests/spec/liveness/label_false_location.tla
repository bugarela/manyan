---- MODULE label_false_location ----
\* A labeled FALSE conjunct of a property is checked whole, as TLC does, and
\* located as SANY locates it, from its label (tlc-028 of
\* model-checker-hardening).
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == [](x >= 0) /\ lbl :: FALSE
====
SPECIFICATION Spec
PROPERTY Prop
