---- MODULE dump_trace_case ----
\* TLC reads -dumpTrace and its format in any case.
\* options: -dumptrace JSON trace.json
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Small == x < 2
====
INIT Init
NEXT Next
INVARIANT Small
