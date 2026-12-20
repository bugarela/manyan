---- MODULE fcnset_union_nat_equal_fcnset ----
\* As TLC: [S -> T] = [U -> V] compares their parts in the equals of the
\* first, which the fingerprint stack trace names before the UNION.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 => [(UNION {{0}, Nat}) -> {}] = {}
Eq == x = 0 => [(UNION {{0}, Nat}) -> {}] = [{0} -> {}]
====
INIT Init
NEXT Next
INVARIANT Eq
