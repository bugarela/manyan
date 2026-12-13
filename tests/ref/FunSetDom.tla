---- MODULE FunSetDom ----
\* [S -> T] of a domain that is a set expression: a product.
EXTENDS Naturals
VARIABLE f
Init == f = [p \in {1, 2} \X {3} |-> FALSE]
Next == \E p \in {1, 2} \X {3} : f' = [f EXCEPT ![p] = ~@]
TypeOK == f \in [{1, 2} \X {3} -> BOOLEAN]
Some == \E p \in DOMAIN f : ~f[p]
====
