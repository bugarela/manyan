---- MODULE module_qualified_constant ----
\* A = [M] v gives a value to a definition of module M, never to a
\* declared constant: A, given none, is TLC's error (Specular D-37: Manyan
\* gave A the value).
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
A = [module_qualified_constant] 1
