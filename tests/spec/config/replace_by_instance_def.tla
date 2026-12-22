\* A <- Num, Num a definition of an unnamed INSTANCE's module: Num with
\* the instance's substitution, K <- 7, as TLC (Specular CR-5).
---- MODULE replace_by_instance_def ----
EXTENDS Naturals, TLC
INSTANCE Num1 WITH K <- 7
A == 1
VARIABLE x
Init == x = A
Next == UNCHANGED x
Inv == x = 8
====
CONSTANT A <- Num
INIT Init
NEXT Next
INVARIANT Inv
