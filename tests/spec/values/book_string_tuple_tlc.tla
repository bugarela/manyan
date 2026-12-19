---- MODULE book_string_tuple_tlc ----
\* As TLC without -strict.
EXTENDS TLC
ASSUME PrintT("a" = <<>>)
====
