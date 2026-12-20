---- MODULE recursive_state_operator_argument ----
\* (#132) A RECURSIVE operator applied to a state-level operator argument
\* under <>. SANY levels Rec(L, 1) a state predicate, so TLC checks it as
\* one and evaluates no part of it without a state; compare
\* mult_operator_argument_recursive_tlc, where SANY levels it constant.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
RECURSIVE Rec(_, _)
Rec(Op(_), n) == IF n = 0 THEN Op(n) ELSE Rec(Op, n - 1)
L(k) == x = 0
Prop == <>Rec(L, 1)
====
SPECIFICATION Spec
PROPERTY Prop
