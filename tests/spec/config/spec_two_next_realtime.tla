---- MODULE spec_two_next_realtime ----
\* RTnow(<<x>>) is a second [][NowNext]_now: TLC refuses the
\* specification, as with any two next-state relations (TLA+ Arena's
\* ModRealTimeBound). Its now duplicates RealTime's, which SANY warns of.
EXTENDS Integers, RealTime
VARIABLES x, now
Init == x = 0 /\ now = 0
Next == x' = 1 - x /\ UNCHANGED now
Spec == Init /\ [][Next]_<<x, now>> /\ RTnow(<<x>>)
====
SPECIFICATION Spec
