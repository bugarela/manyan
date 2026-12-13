---- MODULE DefWhy ----
\* A definition not of the fragment named with the part that is not: a
\* record set with a CHOOSE of no set among its fields.
EXTENDS Naturals
VARIABLE x
None == CHOOSE v : v \notin Nat
Msg == [val : Nat \cup {None}]
Init == x = [val |-> 0]
Next == x' = x
TypeOK == x \in Msg
====
