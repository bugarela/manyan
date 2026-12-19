---- MODULE label_in_except_tlc ----
\* As SANY without -strict: a label inside an EXCEPT is not yet implemented.
CONSTANT f
A == [f EXCEPT ![1] = L :: 2]
====
