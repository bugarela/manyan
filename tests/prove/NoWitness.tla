---- MODULE NoWitness ----
\* open: Lit_qed
\* FairSet over sets ref never gives as a finite set: Nat, a union with it and
\* a set of the state. No premises could hold, so no <Thm>_spec is written;
\* and a bound of the state, which TLA+ takes in the first state, is not read
\* at all (NoWitness.check.lean).
\* unread: Var Held
EXTENDS TLAPS, Naturals
VARIABLES done
vars == <<done>>
Init == done = {}
Finish(p) == p \notin done /\ done' = done \cup {p}
InfAll == Nat
InfNext == \E p \in InfAll : Finish(p)
InfSpec == Init /\ [][InfNext]_vars /\ \A p \in InfAll : WF_vars(Finish(p))
THEOREM Inf == InfSpec => \A p \in InfAll : (p \notin done ~> p \in done)
<1>1. ASSUME NEW p \in InfAll PROVE p \notin done /\ [InfNext]_vars => (p \notin done)' \/ (p \in done)'
  BY DEF InfNext, Finish, vars
<1>2. ASSUME NEW p \in InfAll PROVE p \notin done /\ <<InfNext /\ Finish(p)>>_vars => (p \in done)'
  BY DEF Finish, vars
<1>3. ASSUME NEW p \in InfAll PROVE p \notin done => ENABLED <<Finish(p)>>_vars
  BY DEF Finish, vars
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF InfSpec
VarAll == done
VarNext == \E p \in VarAll : Finish(p)
VarSpec == Init /\ [][VarNext]_vars /\ \A p \in VarAll : WF_vars(Finish(p))
THEOREM Var == VarSpec => \A p \in VarAll : (p \notin done ~> p \in done)
<1>1. ASSUME NEW p \in VarAll PROVE p \notin done /\ [VarNext]_vars => (p \notin done)' \/ (p \in done)'
  BY DEF VarNext, Finish, vars
<1>2. ASSUME NEW p \in VarAll PROVE p \notin done /\ <<VarNext /\ Finish(p)>>_vars => (p \in done)'
  BY DEF Finish, vars
<1>3. ASSUME NEW p \in VarAll PROVE p \notin done => ENABLED <<Finish(p)>>_vars
  BY DEF Finish, vars
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF VarSpec
HeldSpec == Init /\ [][InfNext]_vars /\ \A p \in done : WF_vars(Finish(p))
THEOREM Held == HeldSpec => (done = {} ~> done # {})
<1> QED
  OBVIOUS
LitSpec == Init /\ [][InfNext]_vars /\ \A p \in Nat \cup {0} : WF_vars(Finish(p))
THEOREM Lit == LitSpec => \A p \in Nat \cup {0} : (p \notin done ~> p \in done)
<1> QED
  OBVIOUS
CatAll == Nat \cup {0}
CatNext == \E p \in CatAll : Finish(p)
CatSpec == Init /\ [][CatNext]_vars /\ \A p \in CatAll : WF_vars(Finish(p))
THEOREM Cat == CatSpec => \A p \in CatAll : (p \notin done ~> p \in done)
<1>1. ASSUME NEW p \in CatAll PROVE p \notin done /\ [CatNext]_vars => (p \notin done)' \/ (p \in done)'
  BY DEF CatNext, Finish, vars
<1>2. ASSUME NEW p \in CatAll PROVE p \notin done /\ <<CatNext /\ Finish(p)>>_vars => (p \in done)'
  BY DEF Finish, vars
<1>3. ASSUME NEW p \in CatAll PROVE p \notin done => ENABLED <<Finish(p)>>_vars
  BY DEF Finish, vars
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF CatSpec
====
