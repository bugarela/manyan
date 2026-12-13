---- MODULE LocalInstHidden ----
\* LocalInstA's LOCAL L == INSTANCE LocalInstLib is not seen here.
EXTENDS LocalInstA
ASSUME L!Twice(1) = 2
====
