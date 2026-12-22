---- MODULE StepForms ----
\* open:
\* The forms of a step's proof: DEFINE of two definitions, one of a
\* function; BY of a positional name (<1>1!1, the step's part, so the step
\* is cited) and of an expression (not cited); the steps after them are read.
EXTENDS TLAPS
CONSTANT N, M, S
VARIABLE x
ASSUME NAssumption == N \in S
Init == x = N
Next == x' = x \/ x' = N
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
