---- MODULE strict_big_itf_tlc ----
\* As TLC without -strict: strict_big_itf.
\* options: -deadlock -validateTrace trace.itf.json
EXTENDS Integers
VARIABLE x
Init == x = 2^62
Next == x' = x * 4 + 1
====
INIT Init
NEXT Next
