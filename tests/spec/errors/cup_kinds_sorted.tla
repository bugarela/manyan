---- MODULE cup_kinds_sorted ----
\* TLC makes S \cup T looking for each of T's elements, T enumerated
\* and so sorted, in S as written (not sorted), comparing for equality.
EXTENDS TLC, Integers
ASSUME PrintT({2, 1} \cup {"b", "a"})
====
