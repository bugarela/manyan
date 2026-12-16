---- MODULE RedefStd ----
\* Len from Sequences, defined again: SANY rejects the module.
EXTENDS Naturals, Sequences
VARIABLE x
Len(s) == 7
G == Len(<<>>)
Init == x = G
Next == x' = x
I2 == x = 2
I7 == x = 7
====
