---- MODULE replace_by_variable_refused ----
\* A variable is no operator to substitute: TLC refuses A <- x, as an
\* undefined identifier, where Manyan crashed (Specular D-37).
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
A <- x
