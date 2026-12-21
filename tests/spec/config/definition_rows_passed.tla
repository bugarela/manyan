---- MODULE definition_rows_passed ----
\* As definition_rows, D passed as an operator, substituted, or of two arguments; and one value.
EXTENDS Integers
D(a) == a + 7
E(a) == 1
P(a, b) == 0
One(a) == 0
Ap(F(_), v) == F(v)
ASSUME D(1) = 5
ASSUME E(2) = 6
ASSUME P(1, 2) = 8
ASSUME Ap(D, 1) = 5
ASSUME One(1) = 9 /\ Ap(One, 1) = 9
====
CONSTANTS
  D(0) = 0
  D(1) = 5
  D(2) = 6
  D(3) = 7
  P(1, 2) = 8
  One = 9
  E <- D
