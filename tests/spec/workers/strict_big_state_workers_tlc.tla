---- MODULE strict_big_state_workers_tlc ----
\* As TLC without -strict: the overflow error.
\* options: -workers 2 -deadlock
EXTENDS Integers
VARIABLE x, s
Init == x \in {2^62, -(2^62)} /\ s = {}
Next == x < 2^75 /\ x > -(2^75) /\ x' = x * 2 + 1 /\ s' = s \cup {x \div 3}
Inv == x # 2^67 + 31
TypeOK == x \in Int /\ s \subseteq Int
====
INIT Init
NEXT Next
INVARIANT TypeOK
INVARIANT Inv
