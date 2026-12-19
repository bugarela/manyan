---- MODULE subscript_missing_variable_tlc ----
\* As TLC without -strict.
EXTENDS Naturals
VARIABLES zed, a, mm, b
Init == zed = 0 /\ a = 0 /\ mm = 0 /\ b = 0
Next == zed' = 1 /\ UNCHANGED <<a, mm, b>>
W(v) == <<v, <<mm>>>>
vars == W(zed)
Spec == Init /\ [][Next]_vars
====
SPECIFICATION Spec
