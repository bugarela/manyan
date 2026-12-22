---- MODULE BoundSet ----
\* A set names a bound of its own list, written after it: SANY rejects the
\* module, `x` being unknown there.
EXTENDS Naturals
VARIABLE v
A == \E y \in {x}, x \in {1, 2} : x = y
Init == v = 0
Next == v' = v
====
