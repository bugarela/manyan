---- MODULE strict_big_state_workers ----
\* semantics: TLC overflows at 2^62; -strict's states hold integers past
\* 64 bits with two workers, fingerprinted and printed as manyan-sem's, which violates Inv
\* at depth 6.
\* options: -strict -workers 2 -deadlock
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
