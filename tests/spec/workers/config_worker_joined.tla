---- MODULE config_worker_joined ----
\* TLCGet("config").worker is the check's -workers, also in a worker that
\* joins (-join), which expands with one process. Init reads it first, so
\* the joined worker has its strings and expands the states itself.
\* options: -workers 3
EXTENDS Naturals, TLC
VARIABLE y
Init == y = 0 /\ TLCGet("config").worker > 0
Next == y < 30 /\ y' = y + TLCGet("config").worker
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
