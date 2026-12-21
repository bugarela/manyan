\* SF's subscript primed, through an instance: the argument L!Fib(step + 10)
\* is evaluated once for the prime, not again at each step of fib's recursion.
---- MODULE fairness_primed_recursive ----
EXTENDS Integers
L == INSTANCE Lib
VARIABLE step
Init == step = 0
Next == step < 5 /\ step' = step + 1
Spec == Init /\ [][Next]_step /\ SF_(L!Fib(L!Fib(step + 10)))(FALSE)
P == <>TRUE
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
