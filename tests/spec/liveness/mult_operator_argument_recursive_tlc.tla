---- MODULE mult_operator_argument_recursive_tlc ----
\* As TLC without -strict.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
RECURSIVE Rec(_, _)
Rec(Op(_), n) == IF n = 0 THEN Op(n) ELSE Rec(Op, n - 1)
L(k) == k * x = 0
Prop == <>Rec(L, 1)
====
SPECIFICATION Spec
PROPERTY Prop
