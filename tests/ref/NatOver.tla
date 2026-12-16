---- MODULE NatOver ----
\* Nat <- NatOverride, read as written: the constant Nat of NatOverride's value.
EXTENDS Naturals
VARIABLE s
NatOverride == 0..2
Init == s = 0
Next == s < 3 /\ s' = s + 1
TypeOK == s \in Nat
====
