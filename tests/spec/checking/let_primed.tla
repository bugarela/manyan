---- MODULE let_primed ----
\* A LET's definition of state level read primed and unprimed in an action property.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
One == LET a == x + 1 IN a' = a + 1
Two == LET a == x + 1 b == a + 1 IN b' = b + 1
Oper == LET a == x + 1 Q(i) == a' = i + a IN Q(1)
Bound == \A i \in {1} : LET a == x + i IN a + 1 = a'
Record == LET a == [k |-> <<x>>] IN a.k[1]' = a.k[1] + 1
Up(p) == p' = p + 1
Passed == LET a == x + 1 b == a + 1 IN Up(b)
Prop == [][One /\ Two /\ Oper /\ Bound /\ Record /\ Passed]_x
====
INIT Init
NEXT Next
PROPERTY Prop
CHECK_DEADLOCK FALSE
