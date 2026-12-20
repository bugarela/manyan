---- MODULE union_infinite_element ----
\* UNION of a set that holds Int or Nat, an element of a tuple no one
\* selects, is kept as it is: TLC never builds it.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == /\ <<1, UNION {Int, {1}}>>[1] = 1
       /\ <<UNION {{-1}, Nat}, 2>>[2] = 2
====
INIT Init
NEXT Next
INVARIANT Inv
