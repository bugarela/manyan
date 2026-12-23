---- MODULE Splice ----
\* A module with an instance, extended: written in the place of its
\* EXTENDS, as X_proof over X is.
EXTENDS SpliceX, TLAPS
Start == v = 0
THEOREM Zeroed == Init => C!Zero /\ Start /\ K = 0
  BY KZero DEF Init, C!Zero, Start, ZeroOf
====
