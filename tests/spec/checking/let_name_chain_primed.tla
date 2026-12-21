\* A LET's name defined from another, primed: the other is read in the next state too.
---- MODULE let_name_chain_primed ----
EXTENDS Naturals
VARIABLE x
Init == x = 2
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
P == [][LET f == x IN LET h == f IN h' # 0 \/ f = 7]_x
====
SPECIFICATION Spec
PROPERTY P
