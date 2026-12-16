Labels are not permitted within function-except clauses.
---- MODULE E4335_Test ----
\* semantics: SANY says labels inside EXCEPT are not yet implemented; TLA+ allows them
f[x \in {}] == x
op == [f EXCEPT ![0] = lbl :: 0]
====

