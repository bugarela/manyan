---- MODULE Inline ----
\* open:
\* An instanced module that reaches InlineC twice, as Voting's Consensus
\* does TLAPS: its EXTENDS are written in place.
EXTENDS InlineA, InlineB, TLAPS
K == 1
I == INSTANCE InlineI
THEOREM Sides == I!Sum = Low + High + K
  BY DEF I!Sum, I!Low, I!High, I!Two, I!Double, Low, High, Two, Double, K
====
