---- MODULE strict_constant_init_tlc ----
\* As TLC without -strict: strict_constant_init, refused.
Init == TRUE
Next == FALSE
====
INIT Init
NEXT Next
