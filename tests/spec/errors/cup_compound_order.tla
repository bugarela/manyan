---- MODULE cup_compound_order ----
\* TLC makes S \cup T looking for each of T's elements, T enumerated
\* and so sorted, in S as written (not sorted), comparing for equality.
EXTENDS TLC, Integers
ASSUME PrintT({{1}, {0}} \cup {{"b"}, {"a"}, {"c"}})
====
