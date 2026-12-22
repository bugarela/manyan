---- MODULE FairRange ----
\* open:
\* FairAll with the processes the range 1..N of a constant: <Thm>_spec of
\* any integer N, the set ref computes for Procs its premise.
EXTENDS TLAPS, Naturals
CONSTANT N
VARIABLE done
vars == done
Procs == 1..N
Init == done = {}
Step(p) == p \notin done /\ done' = done \cup {p}
Next == \E p \in Procs : Step(p)
Spec == Init /\ [][Next]_vars /\ \A p \in Procs : WF_vars(Step(p))
THEOREM Live == Spec => \A p \in Procs : (p \notin done) ~> (p \in done)
<1>1. ASSUME NEW p \in Procs PROVE p \notin done /\ [Next]_vars => (p \notin done)' \/ (p \in done)'
  OBVIOUS
<1>2. ASSUME NEW p \in Procs PROVE p \notin done /\ <<Next /\ Step(p)>>_vars => (p \in done)'
  BY DEF Step, vars
<1>3. ASSUME NEW p \in Procs PROVE p \notin done => ENABLED <<Step(p)>>_vars
  BY DEF Step, vars
<1> QED
  BY <1>1, <1>2, <1>3 DEF Spec
====
