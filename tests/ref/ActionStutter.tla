---- MODULE ActionStutter ----
\* As ActionTemporal, without fairness: a behavior may stutter forever.
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
Moves == <><<x' # x>>_x
Later == []([]<>(x = 1) => <><<x' = 2>>_x)
Through == [][x' # 0]_x \/ <>(x = 1)
Ends == <>[][x' = x]_x \/ []<><<x' = 0>>_x
====
