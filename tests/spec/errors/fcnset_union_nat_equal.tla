---- MODULE fcnset_union_nat_equal ----
\* As TLC: [S -> T] = {} enumerates [S -> T] in its equals, which the
\* fingerprint stack trace names before the UNION it fails in.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 => [(UNION {{0}, Nat}) -> {}] = {}
Eq == x = 0 => [(UNION {{0}, Nat}) -> {}] = [{0} -> {}]
====
INIT Init
NEXT Next
INVARIANT Inv
