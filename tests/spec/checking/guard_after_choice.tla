---- MODULE guard_after_choice ----
\* A guard after a choice is evaluated for each branch, as TLC does: the
\* first disjunct holds and x = 7 disables the action, but the second
\* disjunct, through Sorted's recursion, fails (model-checker-hardening
\* manyan-023).
EXTENDS Integers, Sequences
VARIABLE x
RECURSIVE Sorted(_)
Sorted(s) == Len(s) <= 1 \/ (s[1] <= s[2] /\ Sorted(Tail(s)))
Init == x = 0
Next == Sorted(<<1, 2, 3>>) /\ x = 7 /\ x' = x + 1
====
INIT Init
NEXT Next
