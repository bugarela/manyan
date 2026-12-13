---- MODULE RecFcnNext ----
\* A recursive function over a finite set, forced where the next state is
\* not complete yet: x' before y'.
EXTENDS Naturals
VARIABLES x, y
Sum(S) == LET s[T \in SUBSET S] ==
              IF T = {} THEN 0
              ELSE LET m == CHOOSE m \in T : \A d \in T : m <= d IN m + s[T \ {m}]
          IN s[S]
Init == x = 0 /\ y = 0
Next == /\ x' = Sum({1, 2, y})
        /\ y' = (y + 1) % 4
Small == x <= 6
====
