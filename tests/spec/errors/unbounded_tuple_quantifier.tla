---- MODULE unbounded_tuple_quantifier ----
\* A tuple of bound names is bound to a set: \A <<a, b>> : P is a parse
\* error, as SANY's (#144).
VARIABLE x
P == \A <<a, b>> : a = b
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
