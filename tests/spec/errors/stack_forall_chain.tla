\* \A over a large set in an action nests a conjunct for each element: past
\* the stack, TLC's StackOverflowError with the behavior, not a crash.
---- MODULE stack_forall_chain ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (\A i \in 1 .. 100000 : TRUE) /\ x' = CHOOSE n \in {} : TRUE
====
INIT Init
NEXT Next
