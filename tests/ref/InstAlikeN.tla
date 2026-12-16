---- MODULE InstAlikeN ----
VARIABLE x
vars == << x >>
Init == x = 0
Next == x' = IF x = 0 THEN 1 ELSE 0
Inv == vars \in {<< 0 >>, << 1 >>}
====
