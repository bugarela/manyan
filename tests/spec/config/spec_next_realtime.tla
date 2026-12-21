---- MODULE spec_next_realtime ----
\* RTnow(<<x>>) holds the next-state relation [][NowNext]_now, which TLC
\* finds in the operator applied; its now \in Real then fails, Real being
\* a string to TLC (TLA+ Arena's ModRealTimeBound).
EXTENDS Integers, RealTime
VARIABLE x
Init == x = 0 /\ now = 0
Spec == Init /\ RTnow(<<x>>)
====
SPECIFICATION Spec
