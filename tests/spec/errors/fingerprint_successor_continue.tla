---- MODULE fingerprint_successor_continue ----
\* options: -continue
\* A successor holding a set TLC keeps as its definition fails when TLC
\* fingerprints the state, after Next: an unexpected exception with the
\* behavior to the state, whose successor TLC cannot find again, and the
\* record and set that hold it (spectacle's semantic_error1). EXCEPT does
\* not fingerprint the value early. With -continue, the Java stack of
\* comparing the record with its copy, as in TLC 7c00e6c.
EXTENDS Naturals
VARIABLE x
Init == x \in {[a |-> 0], [a |-> 1]}
Next == x' = [x EXCEPT !.a = {x.a \cup {1}}]
====
INIT Init
NEXT Next
