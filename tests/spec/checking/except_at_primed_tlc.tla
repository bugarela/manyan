---- MODULE except_at_primed_tlc ----
\* As TLC without -strict: @ is f[d]'s value in the current state, so @' is
\* that value (tlaplus#1521).
VARIABLES x, f
Init == x = FALSE /\ f = <<FALSE>>
Next == x' = ~x /\ f' = [<<x>> EXCEPT ![1] = @']
Spec == Init /\ [][Next]_<<x, f>>
Inv == x => f[1] = FALSE
====
SPECIFICATION Spec
INVARIANT Inv
