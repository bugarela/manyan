---- MODULE instance_operator_capture ----
\* F <- G: where OpCapture binds a G of its own, F(n) is still this G.
EXTENDS Naturals, TLC
G(z) == z + 1
I == INSTANCE OpCapture WITH F <- G
ASSUME PrintT(<<I!D(1), I!E(1)>>)
====
