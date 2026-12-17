\* book: §15.2.1 p.283-284 — expected: rejected. Overlapping precedence ranges of
\* different (or non-associative) operators make an expression illegal: a + b % c,
\* a % b % c, A \cup B \cap C, P \/ Q /\ R, a = b = c, a => b => c. (SANY, Manyan reject; ref answers.)
---- MODULE SsPrecConflict ----
EXTENDS Integers
VARIABLE x
Init == x = (7 % 4 % 3)
Next == UNCHANGED x
Inv == x \in {1} \cup {2} \cap {3} \/ TRUE /\ FALSE
====
