---- MODULE init_slices_full ----
\* Init in many slices whose states fill a worker's results (as in make
\* test-claims): the slices after the last that fits are the search's.
EXTENDS Naturals
VARIABLE x
Init == \E i \in 1..20000 : x \in 0..9
Next == UNCHANGED x
====
INIT Init
NEXT Next
