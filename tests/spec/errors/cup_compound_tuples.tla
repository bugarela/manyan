---- MODULE cup_compound_tuples ----
\* fuzz diff seeds 144/145 (#134): TLC makes S \cup T looking for each
\* of T's elements in S, comparing for equality: S's first, T's second.
EXTENDS TLC, Integers
ASSUME PrintT({<<0>>} \cup {<<"a">>})
====
