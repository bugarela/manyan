---- MODULE subseq_invariant_state ----
\* SubSeq outside the domain of a sequence held in a state is TLC's error.
EXTENDS Integers, Sequences
VARIABLE x
Init == x \in {<<>>, <<1>>}
Next == UNCHANGED x
Inv == Len(SubSeq(x, 1, 2)) <= 1
====
INIT Init
NEXT Next
INVARIANT Inv
