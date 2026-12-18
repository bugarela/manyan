---- MODULE tlcset_invariant ----
\* An invariant that counts its checks in a register checks each state
\* once, with workers too: the registers sum to the distinct states not
\* initial (an initial state's sets every worker's register, as TLC's main
\* thread does). A third of the steps read every worker's registers, which
\* a worker leaves to the search, as states their successors share.
EXTENDS Naturals, Sequences, TLC
VARIABLE x, y
Init == x \in 0..299 /\ y = 0
Next == /\ y < 6
        /\ y' = y + 1
        /\ \/ x' = (x + y) % 300
           \/ x % 3 = 0 /\ TLCGet("all") = TLCGet("all") /\ x' = x
ASSUME TLCSet(1, 0)
Inv == y = 0 \/ TLCSet(1, TLCGet(1) + 1)
RECURSIVE Sum(_, _)
Sum(t, i) == IF i > Len(t) THEN 0 ELSE t[i] + Sum(t, i + 1)
Checked == PrintT(<<"invariant checked", Sum(TLCGet("all")[1], 1)>>)
====
INIT Init
NEXT Next
INVARIANT Inv
POSTCONDITION Checked
CHECK_DEADLOCK FALSE
