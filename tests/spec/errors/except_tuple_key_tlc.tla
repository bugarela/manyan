---- MODULE except_tuple_key_tlc ----
\* As TLC without -strict.
EXTENDS Naturals, TLC
VARIABLE rec
Init == rec = ("m" :> 0)
Drop == rec' = <<>>
Update == rec' = [rec EXCEPT !["m"] = 2]
Next == Drop \/ Update
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
