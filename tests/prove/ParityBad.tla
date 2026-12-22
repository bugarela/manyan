---- MODULE ParityBad ----
\* open: Odds Least Halves Truncates
\* An odd sum is not even, a least of two is not below both, halving loses the
\* odd one, and `\div` rounds down, not toward zero.
EXTENDS Integers, TLAPS
Even(x) == x % 2 = 0
Min(m, n) == IF m < n THEN m ELSE n
THEOREM Odds == \A x \in Nat : Even(x + x + 1)
  BY DEF Even
THEOREM Least == \A m \in Nat : \A n \in Nat : Min(m, n) < m
  BY DEF Min
THEOREM Halves == \A x \in Int : 2 * (x \div 2) = x
  OBVIOUS
THEOREM Truncates == (0 - 3) \div 2 = 0 - 1
  OBVIOUS
====
