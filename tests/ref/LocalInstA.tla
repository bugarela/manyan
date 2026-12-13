---- MODULE LocalInstA ----
\* Its instances of LocalInstLib are its own: LOCAL.
EXTENDS Naturals
LOCAL INSTANCE LocalInstLib
LOCAL L == INSTANCE LocalInstLib
AFour == Twice(2) + L!Twice(0)
====
