---- MODULE FairOne ----
\* open:
\* Each process weakly fair: one of them ends. Its fairness is that of
\* `\A p \in Procs` at a process of another name, and at a constant.
EXTENDS TLAPS
CONSTANTS t, u
Procs == {t, u}
VARIABLE done
vars == done
Init == done = {}
Step(p) == p \notin done /\ done' = done \cup {p}
Next == \E p \in Procs : Step(p)
Spec == Init /\ [][Next]_vars /\ \A p \in Procs : WF_vars(Step(p))
THEOREM One == ASSUME NEW q \in Procs PROVE Spec => ((q \notin done) ~> (q \in done))
<1>1. q \notin done /\ [Next]_vars => (q \notin done)' \/ (q \in done)'
  OBVIOUS
<1>2. q \notin done /\ <<Next /\ Step(q)>>_vars => (q \in done)'
  BY DEF Step, vars
<1>3. q \notin done => ENABLED <<Step(q)>>_vars
  BY DEF Step, vars
<1> QED
  BY <1>1, <1>2, <1>3 DEF Spec
THEOREM Two == Spec => ((t \notin done) ~> (t \in done))
<1>0. t \in Procs
  BY DEF Procs
<1>1. t \notin done /\ [Next]_vars => (t \notin done)' \/ (t \in done)'
  OBVIOUS
<1>2. t \notin done /\ <<Next /\ Step(t)>>_vars => (t \in done)'
  BY DEF Step, vars
<1>3. t \notin done => ENABLED <<Step(t)>>_vars
  BY DEF Step, vars
<1> QED
  BY <1>0, <1>1, <1>2, <1>3 DEF Spec
====
