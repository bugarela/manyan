---- MODULE back_into_root_tlc ----
\* As TLC without -strict: the lasso's cycle comes back into the state it
\* starts in, and is printed stuttering there.
\* options: -fp 0
EXTENDS Naturals
VARIABLE s
Init == s \in {2, 5}
Next == s' \in <<{1, 4}, {4}, {1, 5}, {1, 3, 4}, {}>>[s]
A == s' \in <<{1, 4}, {}, {1}, {3}, {}>>[s]
Spec == Init /\ [][Next]_s /\ WF_s(A)
P == (TRUE ~> (s \in {1, 4})) ~> FALSE
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
