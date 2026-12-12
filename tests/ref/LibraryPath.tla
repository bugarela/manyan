---- MODULE LibraryPath ----
\* A module of a directory of -DTLA-Library.
EXTENDS Lib
VARIABLE v
Init == v = 0
Next == v < 2 /\ v' = v + 1
Inv == v \in Range(<<0, 1, 2>>)
====
