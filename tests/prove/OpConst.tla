---- MODULE OpConst ----
\* open: Wrong
\* An operator constant: F, any operator of values. Closed holds of every
\* F that maps S into S, as does Safety, whose invariant is read in a
\* scope where F means an operator of values. Wrong does not hold of
\* every F (F(0) need not be 0). A step cites the assumption FS by its
\* name, which gives it FS's claim.
EXTENDS Naturals, TLAPS
CONSTANT F(_), S
VARIABLE x
ASSUME FS == \A s \in S : F(s) \in S
Init == x \in S
Next == x' = F(x)
Spec == Init /\ [][Next]_x
THEOREM Closed == \A s \in S : F(F(s)) \in S
<1>1. \A s \in S : F(s) \in S
  BY FS
<1> QED
  BY <1>1
THEOREM Safety == Spec => [](x \in S)
<1>1. Init => x \in S
  BY DEF Init
<1>2. x \in S /\ [Next]_x => (x \in S)'
  BY FS DEF Next
<1>3. x \in S => x \in S
  OBVIOUS
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
THEOREM Wrong == F(0) = 0
  OBVIOUS
====
