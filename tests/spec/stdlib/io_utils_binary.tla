---- MODULE io_utils_binary ----
\* options: -allow-io
\* IOUtils' IOSerialize and IODeserialize, TLC's binary values: a value
\* written and read back, plain and gzip'd, and one TLC wrote (tlc.bin and
\* tlc.gz: two records, the second's field names referring back to the
\* first's, a set and a function of an interval).
EXTENDS IOUtils, TLC, Integers
V == <<TRUE, -5, "ab", [b |-> 1, a |-> {2, 1}], 1..3, [i \in {"x", "y"} |-> <<>>], {}, SUBSET {1}, 2147483647>>
ASSUME IOSerialize(V, "v.bin", FALSE) /\ IOSerialize(V, "v.gz", TRUE)
ASSUME PrintT(<<IODeserialize("v.bin", FALSE) = V, IODeserialize("v.gz", TRUE) = V>>)
ASSUME PrintT(IODeserialize("tlc.bin", FALSE))
ASSUME PrintT(IODeserialize("tlc.gz", TRUE) = IODeserialize("tlc.bin", FALSE))
====
