---- MODULE FairSetBad ----
\* open: Cup_qed Cross_qed Sub_qed Filt_qed Map_qed
\* FairSet with Noop weakly fair: the property is false over each set.
EXTENDS TLAPS
CONSTANT Procs
VARIABLES done
vars == <<done>>
Init == done = {}
Finish(p) == p \notin done /\ done' = done \cup {p}
Noop(p) == UNCHANGED done

CupAll == Procs \cup {0}
CupNext == \E p \in CupAll : Finish(p)
CupSpec == Init /\ [][CupNext]_vars /\ \A p \in CupAll : WF_vars(Noop(p))
THEOREM Cup == CupSpec => \A p \in CupAll : (p \notin done ~> p \in done)
<1>1. ASSUME NEW p \in CupAll PROVE p \notin done /\ [CupNext]_vars => (p \notin done)' \/ (p \in done)'
  BY DEF CupNext, Finish, vars
<1>2. ASSUME NEW p \in CupAll PROVE p \notin done /\ <<CupNext /\ Finish(p)>>_vars => (p \in done)'
  BY DEF Finish, vars
<1>3. ASSUME NEW p \in CupAll PROVE p \notin done => ENABLED <<Finish(p)>>_vars
  BY DEF Finish, vars
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF CupSpec

CrossAll == Procs \X Procs
CrossNext == \E p \in CrossAll : Finish(p)
CrossSpec == Init /\ [][CrossNext]_vars /\ \A p \in CrossAll : WF_vars(Noop(p))
THEOREM Cross == CrossSpec => \A p \in CrossAll : (p \notin done ~> p \in done)
<1>1. ASSUME NEW p \in CrossAll PROVE p \notin done /\ [CrossNext]_vars => (p \notin done)' \/ (p \in done)'
  BY DEF CrossNext, Finish, vars
<1>2. ASSUME NEW p \in CrossAll PROVE p \notin done /\ <<CrossNext /\ Finish(p)>>_vars => (p \in done)'
  BY DEF Finish, vars
<1>3. ASSUME NEW p \in CrossAll PROVE p \notin done => ENABLED <<Finish(p)>>_vars
  BY DEF Finish, vars
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF CrossSpec

SubAll == SUBSET Procs
SubNext == \E p \in SubAll : Finish(p)
SubSpec == Init /\ [][SubNext]_vars /\ \A p \in SubAll : WF_vars(Noop(p))
THEOREM Sub == SubSpec => \A p \in SubAll : (p \notin done ~> p \in done)
<1>1. ASSUME NEW p \in SubAll PROVE p \notin done /\ [SubNext]_vars => (p \notin done)' \/ (p \in done)'
  BY DEF SubNext, Finish, vars
<1>2. ASSUME NEW p \in SubAll PROVE p \notin done /\ <<SubNext /\ Finish(p)>>_vars => (p \in done)'
  BY DEF Finish, vars
<1>3. ASSUME NEW p \in SubAll PROVE p \notin done => ENABLED <<Finish(p)>>_vars
  BY DEF Finish, vars
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF SubSpec

FiltAll == {q \in Procs : q # 0}
FiltNext == \E p \in FiltAll : Finish(p)
FiltSpec == Init /\ [][FiltNext]_vars /\ \A p \in FiltAll : WF_vars(Noop(p))
THEOREM Filt == FiltSpec => \A p \in FiltAll : (p \notin done ~> p \in done)
<1>1. ASSUME NEW p \in FiltAll PROVE p \notin done /\ [FiltNext]_vars => (p \notin done)' \/ (p \in done)'
  BY DEF FiltNext, Finish, vars
<1>2. ASSUME NEW p \in FiltAll PROVE p \notin done /\ <<FiltNext /\ Finish(p)>>_vars => (p \in done)'
  BY DEF Finish, vars
<1>3. ASSUME NEW p \in FiltAll PROVE p \notin done => ENABLED <<Finish(p)>>_vars
  BY DEF Finish, vars
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF FiltSpec

MapAll == {<<q>> : q \in Procs}
MapNext == \E p \in MapAll : Finish(p)
MapSpec == Init /\ [][MapNext]_vars /\ \A p \in MapAll : WF_vars(Noop(p))
THEOREM Map == MapSpec => \A p \in MapAll : (p \notin done ~> p \in done)
<1>1. ASSUME NEW p \in MapAll PROVE p \notin done /\ [MapNext]_vars => (p \notin done)' \/ (p \in done)'
  BY DEF MapNext, Finish, vars
<1>2. ASSUME NEW p \in MapAll PROVE p \notin done /\ <<MapNext /\ Finish(p)>>_vars => (p \in done)'
  BY DEF Finish, vars
<1>3. ASSUME NEW p \in MapAll PROVE p \notin done => ENABLED <<Finish(p)>>_vars
  BY DEF Finish, vars
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF MapSpec
====
