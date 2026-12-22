---- MODULE replace_spec_operator ----
\* The configuration replaces Sp, which Spec applies to an argument, by
\* Sp2, which holds the initial predicate and [][Next]_x: Manyan follows
\* Sp2, as TLC (Specular D-16: no initial predicate, it said).
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 6 /\ x' = x + 1
Sp(k) == Init /\ [][FALSE]_x
Sp2(k) == Init /\ [][Next]_x
Spec == Sp(1)
Inv == x < 5
====
SPECIFICATION Spec
CONSTANT Sp <- Sp2
INVARIANT Inv
CHECK_DEADLOCK FALSE
