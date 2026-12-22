---- MODULE ActionTemporal ----
\* <><<A>>_v and [][A]_v anywhere in a temporal formula, forms TLC does not
\* all check; manyan-sem decides them (Specifying Systems 8.1, 16.2.4).
EXTENDS Naturals
VARIABLE x
Next == x' = (x + 1) % 3
Spec == x = 0 /\ [][Next]_x /\ WF_x(Next)
Often == []<><<x' = 0>>_x
Never == <>[][x' # 0]_x
Again == []([]<>(x = 1) => <><<x' = x + 1>>_x)
NoStep == <><<x' = 2 /\ x = 0>>_x
Leads == [](x = 0 => <><<x' = 2>>_x)
Either == [][x' > x]_x \/ <>(x = 2)
Neither == [][x' > x]_x \/ <>(x = 5)
Nested == []([][x' # 0]_x \/ <><<x' = 0>>_x)
====
