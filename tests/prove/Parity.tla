---- MODULE Parity ----
\* open:
\* `%`, `\div`, `<` and `IF` over `Nat` and `Int`.
EXTENDS Integers, TLAPS
Even(x) == x % 2 = 0
Odd(x) == x % 2 = 1
Min(m, n) == IF m < n THEN m ELSE n
THEOREM Double == \A x \in Nat : Even(x + x)
  BY DEF Even
THEOREM Either == \A z \in Int : Even(z) \/ Odd(z)
  BY DEF Even, Odd
THEOREM Least == \A m \in Nat : \A n \in Nat :
                   Min(m, n) \in Nat /\ Min(m, n) <= m /\ Min(m, n) <= n
  BY DEF Min
THEOREM Floor == \A x \in Int : 2 * (x \div 2) <= x /\ x < 2 * (x \div 2) + 2
  OBVIOUS
THEOREM Below == (0 - 3) \div 2 = 0 - 2 /\ (0 - 3) % 2 = 1
  OBVIOUS
====
