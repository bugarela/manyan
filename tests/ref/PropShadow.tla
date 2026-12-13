---- MODULE PropShadow ----
\* A quantifier binding a definition's name (SANY refuses it): the name is
\* the value bound, FALSE, not the definition, so the property is violated.
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = 1 - x]_x
CanStep == ENABLED (x' = 1 - x)
Shadow == \A CanStep \in {FALSE} : []CanStep
====
