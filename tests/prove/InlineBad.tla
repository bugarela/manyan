---- MODULE InlineBad ----
\* open: Sides
\* A false claim of Inline's instance stays open.
EXTENDS InlineA, InlineB, TLAPS
K == 1
I == INSTANCE InlineI
THEOREM Sides == I!Sum = Low + High
  BY DEF I!Sum, I!Low, I!High, I!Two, I!Double, Low, High, Two, Double, K
====
