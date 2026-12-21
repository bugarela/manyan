---- MODULE string_units_domain ----
\* As string_units, past a string's end.
EXTENDS Sequences, TLC
ASSUME PrintT(SubSeq("é", 2, 2))
====
