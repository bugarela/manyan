---- MODULE BoundSet ----
\* rejects: x, named in a set of the bounds that bind it
\* A theorem's statement that SANY rejects: the module is refused, not the
\* theorem skipped.
EXTENDS TLAPS
THEOREM Two == ASSUME NEW S PROVE \E x \in S, y \in {x} : y \in S
  OBVIOUS
====
