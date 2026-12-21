---- MODULE let_primed ----
\* As checking/let_primed, of a step that recurs.
EXTENDS Integers
VARIABLE x
Next == x' = 1 - x
Spec == x = 0 /\ [][Next]_x /\ WF_x(Next)
One == LET a == x + 1 IN a' = a + 1
Two == LET a == x + 1 b == a + 1 IN b' = b + 1
Oper == LET a == x + 1 Q(i) == a' = i + a IN Q(1)
Bound == \A i \in {1} : LET a == x + i IN a + 1 = a'
Record == LET a == [k |-> <<x>>] IN a.k[1]' = a.k[1] + 1
Up(p) == p' = p + 1
Passed == LET a == x + 1 b == a + 1 IN Up(b)
POne == []<><<One>>_x
PTwo == []<><<Two>>_x
POper == []<><<Oper>>_x
PBound == []<><<Bound>>_x
PRecord == []<><<Record>>_x
PPassed == []<><<Passed>>_x
====
SPECIFICATION Spec
PROPERTIES POne PTwo POper PBound PRecord PPassed
