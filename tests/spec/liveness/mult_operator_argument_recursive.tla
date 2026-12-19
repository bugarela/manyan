---- MODULE mult_operator_argument_recursive ----
\* semantics: TLC evaluates the application as a constant, without a state,
\* and fails on x; Rec(L, 1) is L(0), a state predicate, so the property holds (#131)
\* (tlc-015) As mult_operator_argument through a RECURSIVE operator, which
\* TLC does not expand. Manyan bounds its level by its arguments', an
\* operator argument by its body's.
\* options: -deadlock -strict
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
