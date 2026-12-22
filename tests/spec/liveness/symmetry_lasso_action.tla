\* options: -fp 0
\* Under symmetry a lasso's steps are named by the action that takes them,
\* found as TLC finds it, replaying each: the step back into the cycle from
\* pc = (a :> 0 @@ b :> 2) is C(b)'s, though C(a)'s reached a state of the
\* fingerprint first (Specular D-26).
---- MODULE symmetry_lasso_action ----
EXTENDS Integers, TLC
CONSTANT S
VARIABLES pc, n
Sym == Permutations(S)
Init == pc = [s \in S |-> 0] /\ n = 0
A(s) == pc[s] = 0 /\ pc' = [pc EXCEPT ![s] = 1] /\ n' = n
B(s) == pc[s] = 1 /\ pc' = [pc EXCEPT ![s] = 2] /\ n' = 1 - n
C(s) == pc[s] = 2 /\ pc' = [pc EXCEPT ![s] = 0] /\ n' = n
Next == \E s \in S : A(s) \/ B(s) \/ C(s)
Spec == Init /\ [][Next]_<<pc, n>> /\ WF_<<pc, n>>(Next)
P == <>[](n = 0)
====
CONSTANT S = {a, b}
SPECIFICATION Spec
PROPERTY P
SYMMETRY Sym
