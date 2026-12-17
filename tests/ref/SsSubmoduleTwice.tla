\* book: §17.5.7 p.332 — expected: rejected; a submodule is legal "iff the module name N is not defined in CC" (ref answers)
---- MODULE SsSubmoduleTwice ----
VARIABLE x
---- MODULE S ----
D == 1
====
---- MODULE S ----
D == 2
====
Init == x = 0
Next == x' = x
====
