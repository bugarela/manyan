---- MODULE instance_enabled_call_tlc ----
\* options: -continue
\* As TLC without -strict: an operator passed in, called in ENABLED, is
\* evaluated in the context of the call, so the instance's variables it
\* primes are taken by name as the call's are.
EXTENDS Naturals
-------- MODULE N --------
VARIABLES u, v
Try(Op(_)) == ENABLED Op(u)
Try2(Op(_, _)) == ENABLED Op(u, v)
H3 == Try(LAMBDA y : u' = TRUE /\ y' = FALSE)
D2(y) == u' = TRUE /\ y' = FALSE
H4 == Try(D2)
H5 == \E z \in {TRUE} : Try(LAMBDA y : u' = z /\ y' = ~z)
H6 == Try2(LAMBDA a, b : u' = TRUE /\ a' = FALSE /\ b' = TRUE)
H7 == Try(LAMBDA y : v' = TRUE /\ y' = FALSE)
==========================
VARIABLE x
I == INSTANCE N WITH u <- x, v <- x
Init == x = FALSE
Next == UNCHANGED x
Lambda == ~I!H3
Named == ~I!H4
Bound == ~I!H5
Two == ~I!H6
Other == ~I!H7
====
INIT Init
NEXT Next
INVARIANT Lambda Named Bound Two Other
