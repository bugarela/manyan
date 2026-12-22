---- MODULE spec_instance_call_args ----
\* A specification's conjuncts that are an instance's operators applied
\* to arguments: I!In(0) is its initial predicate, with no fairness, so
\* Live is violated by stuttering, as TLC finds (Specular D-15: it had no
\* initial state and no error).
EXTENDS Integers
VARIABLE x
I == INSTANCE Counter WITH u <- x
Next == x < 6 /\ x' = x + 1
Spec == I!In(0) /\ [][Next]_x
FairSpec == I!In(0) /\ I!Box(2) /\ I!Fair(2)
Live == <>(x = 6)
====
SPECIFICATION Spec
PROPERTY Live
CHECK_DEADLOCK FALSE
