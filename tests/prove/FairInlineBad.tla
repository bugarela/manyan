---- MODULE FairInlineBad ----
\* open: Cup_qed Cross_qed Range_qed Filt_qed
\* FairInline with Noop weakly fair: the property is false over each set.
EXTENDS TLAPS, Naturals
CONSTANTS Procs, N
VARIABLES done
vars == <<done>>
Init == done = {}
Finish(p) == p \notin done /\ done' = done \cup {p}
Noop(p) == UNCHANGED done

CupNext == \E p \in Procs \cup {0} : Finish(p)
CupSpec == Init /\ [][CupNext]_vars /\ \A p \in Procs \cup {0} : WF_vars(Noop(p))
THEOREM Cup == CupSpec => \A p \in Procs \cup {0} : (p \notin done ~> p \in done)
<1>1. ASSUME NEW p \in Procs \cup {0} PROVE p \notin done /\ [CupNext]_vars => (p \notin done)' \/ (p \in done)'
  BY DEF CupNext, Finish, vars
<1>2. ASSUME NEW p \in Procs \cup {0} PROVE p \notin done /\ <<CupNext /\ Finish(p)>>_vars => (p \in done)'
  BY DEF Finish, vars
<1>3. ASSUME NEW p \in Procs \cup {0} PROVE p \notin done => ENABLED <<Finish(p)>>_vars
  BY DEF Finish, vars
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF CupSpec

CrossNext == \E p \in Procs \X Procs : Finish(p)
CrossSpec == Init /\ [][CrossNext]_vars /\ \A p \in Procs \X Procs : WF_vars(Noop(p))
THEOREM Cross == CrossSpec => \A p \in Procs \X Procs : (p \notin done ~> p \in done)
<1>1. ASSUME NEW p \in Procs \X Procs PROVE p \notin done /\ [CrossNext]_vars => (p \notin done)' \/ (p \in done)'
  BY DEF CrossNext, Finish, vars
<1>2. ASSUME NEW p \in Procs \X Procs PROVE p \notin done /\ <<CrossNext /\ Finish(p)>>_vars => (p \in done)'
  BY DEF Finish, vars
<1>3. ASSUME NEW p \in Procs \X Procs PROVE p \notin done => ENABLED <<Finish(p)>>_vars
  BY DEF Finish, vars
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF CrossSpec

RangeNext == \E p \in 1..N : Finish(p)
RangeSpec == Init /\ [][RangeNext]_vars /\ \A p \in 1..N : WF_vars(Noop(p))
THEOREM Range == RangeSpec => \A p \in 1..N : (p \notin done ~> p \in done)
<1>1. ASSUME NEW p \in 1..N PROVE p \notin done /\ [RangeNext]_vars => (p \notin done)' \/ (p \in done)'
  BY DEF RangeNext, Finish, vars
<1>2. ASSUME NEW p \in 1..N PROVE p \notin done /\ <<RangeNext /\ Finish(p)>>_vars => (p \in done)'
  BY DEF Finish, vars
<1>3. ASSUME NEW p \in 1..N PROVE p \notin done => ENABLED <<Finish(p)>>_vars
  BY DEF Finish, vars
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF RangeSpec

FiltNext == \E p \in {q \in Procs : q # 0} : Finish(p)
FiltSpec == Init /\ [][FiltNext]_vars /\ \A p \in {q \in Procs : q # 0} : WF_vars(Noop(p))
THEOREM Filt == FiltSpec => \A p \in {q \in Procs : q # 0} : (p \notin done ~> p \in done)
<1>1. ASSUME NEW p \in {q \in Procs : q # 0} PROVE p \notin done /\ [FiltNext]_vars => (p \notin done)' \/ (p \in done)'
  BY DEF FiltNext, Finish, vars
<1>2. ASSUME NEW p \in {q \in Procs : q # 0} PROVE p \notin done /\ <<FiltNext /\ Finish(p)>>_vars => (p \in done)'
  BY DEF Finish, vars
<1>3. ASSUME NEW p \in {q \in Procs : q # 0} PROVE p \notin done => ENABLED <<Finish(p)>>_vars
  BY DEF Finish, vars
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF FiltSpec
====
