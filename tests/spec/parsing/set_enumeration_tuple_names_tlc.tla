---- MODULE set_enumeration_tuple_names_tlc ----
\* As TLC without -strict: SANY takes the tuple of names for a binder.
EXTENDS Naturals, TLC
S == {<<1, 2>>}
a == 1
e == 2
ASSUME PrintT({<<a, e>> \in S})
====
