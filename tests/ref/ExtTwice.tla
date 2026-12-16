---- MODULE ExtTwice ----
\* Two modules it extends give G: SANY warns, and keeps the first.
EXTENDS TwiceA, TwiceB
VARIABLE x
Init == x = G
Next == x' = x
I2 == x = 2
I7 == x = 7
====
