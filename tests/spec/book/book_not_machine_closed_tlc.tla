---- MODULE book_not_machine_closed_tlc ----
\* book: §14.1 p.230 "you cannot use TLC to check that a non-machine-closed
\* specification satisfies a safety property" — expected Invariant P is
\* violated (TLC checks Init /\ [][Next]_x => []P, ignoring WF), though
\* Spec, whose WF_x(x' = 5) no step can meet, has no behavior (§16.2.3:
\* ENABLED (x' = 5) is TRUE everywhere). As TLC without -strict.
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = 1 - x]_x /\ WF_x(x' = 5)
P == [](x = 0)
====
SPECIFICATION Spec
PROPERTY P
