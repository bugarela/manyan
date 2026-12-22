---- MODULE json_large_integers ----
\* options: -allow-io
\* A JSON number past 64 bits, or a decimal, is Gson's getAsInt as TLC
\* reads it: Java's BigDecimal intValue, the low 32 bits of its integer
\* part (Specular D-29).
EXTENDS Json, TLC
ASSUME PrintT(JsonDeserialize("numbers.json"))
ASSUME PrintT(JsonDeserialize("decimals.json"))
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
