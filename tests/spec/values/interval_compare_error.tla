---- MODULE interval_compare_error ----
\* make fuzz-grid: TLC names an interval in a comparison error by its
\* elements (toSetEnum), as {1, 2}.
EXTENDS Integers, TLC
ASSUME PrintT(1..2 = <<>>)
====
