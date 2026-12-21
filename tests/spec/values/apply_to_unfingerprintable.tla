\* A function applied to a set TLC keeps as its definition, as Nat or
\* SUBSET Int, is found by equality: no fingerprint of the argument.
---- MODULE apply_to_unfingerprintable ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == /\ [e \in {Nat, Int} |-> x < 2][Nat]
       /\ [e \in {SUBSET Int} |-> TRUE][SUBSET Int]
====
INIT Init
NEXT Next
INVARIANT Inv
