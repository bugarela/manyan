---- MODULE recursive_param_primed_indirect ----
\* A recursive operator's argument primed other than by ': in UNCHANGED,
\* as a subscript, or passed to an operator that primes it, is SANY's
\* error, as a' is (Specular D-23: the module was checked). Its argument
\* in the action of [E(a)]_x is not primed.
EXTENDS Integers
VARIABLE x
Init == x = 0
P(b) == b' = b + 1
E(b) == b = 1
RECURSIVE R(_, _)
R(a, n) == IF n = 0 THEN [E(a)]_x /\ x' = x + 1 ELSE R(a, n - 1)
RECURSIVE U(_, _)
U(a, n) == IF n = 0 THEN UNCHANGED a /\ x' = x + 1 ELSE U(a, n - 1)
RECURSIVE S(_, _)
S(a, n) == IF n = 0 THEN <<x' = x + 1>>_<<a, x>> ELSE S(a, n - 1)
RECURSIVE C(_, _)
C(a, n) == IF n = 0 THEN P(a) ELSE C(a, n - 1)
Next == x < 2 /\ R(x, 1) /\ U(x, 1) /\ S(x, 1) /\ C(x, 1)
====
INIT Init
NEXT Next
