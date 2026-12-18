---- MODULE csv_steps ----
\* options: -allow-io
\* Each step appends a line to a file and counts its lines: the file is
\* the check's, also where a worker that joins (-join) finds the step.
EXTENDS Naturals, CSV, TLC
VARIABLE x, y
Init == x = 0 /\ y = 0
Next == x < 6 /\ CSVWrite("%1$s", <<x>>, "log.csv") /\ x' = x + 1 /\ y' = CSVRecords("log.csv") /\ PrintT(<<x, y'>>)
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
