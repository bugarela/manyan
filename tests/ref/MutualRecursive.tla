---- MODULE MutualRecursive ----
\* Operators that apply each other (RECURSIVE), in the next-state action,
\* the invariant and under UNCHANGED, where F(1) is the same in every state.
EXTENDS Naturals
VARIABLE x
RECURSIVE Odd(_)
Even(n) == IF n = 0 THEN TRUE ELSE Odd(n - 1)
Odd(n) == IF n = 0 THEN FALSE ELSE Even(n - 1)
K(y) == 1
RECURSIVE G(_)
F(n) == G(n)
G(n) == K(F(n))
Init == x = 0
Next == x < 4 /\ x' = x + 1 /\ Odd(x') = ~Even(x') /\ UNCHANGED F(1)
Inv == Even(x) = (x % 2 = 0)
====
