---- MODULE Locals ----
\* LOCAL definitions are their module's own: LocB's Helper is not LocC's,
\* and neither is this module's, which may define Helper itself, nor its
\* Sum, though a RECURSIVE declares it: Manyan exports it as SANY does but
\* under -strict.
EXTENDS LocB, LocC
I == INSTANCE LocB
Helper == 7
Sum(n) == 100
ASSUME FromB = 2
ASSUME FromC = 3
ASSUME I!FromB = 2
ASSUME Helper = 7
ASSUME Sum(3) = 100
====
