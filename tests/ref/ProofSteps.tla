---- MODULE ProofSteps ----
\* A theorem's statement ends where its proof begins: <1>1 is a step,
\* not x < 1 > 1 (Specifying Systems 15.2.1: < and > do not chain). L is
\* the statement, a definition the invariant uses.
EXTENDS Naturals
VARIABLE x
LEMMA L ==
x \in 0..2
<1>1. x \in Nat
  OBVIOUS
<1>. QED
  BY <1>1
Init == x = 0
Next == x' = (x + 1) % 3
Inv == L
====
