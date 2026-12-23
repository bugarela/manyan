---- MODULE recfun_tuple_applied ----
\* In its own body, a recursive function of a tuple applied to two
\* arguments, as SANY accepts it there (#144); outside it, f[2, 1] is an
\* error (tests/lint/fcn_wrong_arity).
EXTENDS Naturals
VARIABLE x
f[<<a, b>> \in (0..2) \X (0..2)] == IF a = 0 THEN b ELSE f[a - 1, b]
Init == x = f[<<2, 1>>]
Next == UNCHANGED x
Inv == x = 1
====
INIT Init
NEXT Next
INVARIANT Inv
