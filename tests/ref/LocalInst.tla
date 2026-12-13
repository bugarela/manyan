---- MODULE LocalInst ----
\* A LOCAL INSTANCE's definitions are hidden from a module extending the
\* one that has it: LocalInstT's Twice is the only one seen here.
EXTENDS LocalInstA
INSTANCE LocalInstT
ASSUME F = 101
ASSUME AFour = 4
ASSUME Twice(1) = 101
====
