---- MODULE label_in_except ----
\* semantics: SANY says labels inside EXCEPT are not yet implemented; TLA+ allows them
CONSTANT f
A == [f EXCEPT ![1] = L :: 2]
====
