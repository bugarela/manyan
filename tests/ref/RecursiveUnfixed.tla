---- MODULE RecursiveUnfixed ----
\* R(0) is fixed by no finite expansion, yet TLC and ref model find 3 in it.
\* Open: whether TLA+ 2 makes this TRUE (lean/README.md); ref proof leaves it.
EXTENDS Naturals
RECURSIVE R(_)
R(n) == {x \in Nat : x = n \/ x \in R(n + 1)}
ASSUME 3 \in R(0)
====
