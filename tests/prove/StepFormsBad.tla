---- MODULE StepFormsBad ----
\* open: Safety_12
\* StepForms, x stepping to any M: <1>2 is false and stays open.
EXTENDS TLAPS
CONSTANT N, M, S
VARIABLE x
ASSUME NAssumption == N \in S
Init == x = N
Next == x' = x \/ x' = M
Spec == Init /\ [][Next]_x
THEOREM Safety == Spec => [](x \in S)
<1> DEFINE P == x \in S
           Q[i \in S] == i
<1>1. Init => P
  BY NAssumption DEF Init
<1>2. P /\ [Next]_x => P'
  BY <1>1!1, N \in S, NAssumption DEF Next
<1>3. Q = [i \in S |-> i]
  OBVIOUS
<1>4. P => x \in S
  OBVIOUS
<1> QED
  BY <1>1, <1>2, <1>4, PTL DEF Spec
====
