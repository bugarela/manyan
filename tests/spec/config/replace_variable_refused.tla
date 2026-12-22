---- MODULE replace_variable_refused ----
\* A variable is no name to substitute for: TLC refuses x <- G, as a name
\* the spec does not have, where Manyan ignored the line (Specular D-37).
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
A = 1
x <- G
