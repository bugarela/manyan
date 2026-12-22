---- MODULE model_value_symbol ----
\* A model value may be any token, a symbol too: <> (Specular D-37: a
\* syntax error, it was).
EXTENDS Naturals, TLC
CONSTANT A
VARIABLE x
G == 5
Init == x = 0 /\ PrintT(A)
Next == x' = (x + 1) % 3
====
INIT Init
NEXT Next
CONSTANT
A = <>
