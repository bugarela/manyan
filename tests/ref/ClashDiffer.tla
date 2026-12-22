---- MODULE ClashDiffer ----
\* SANY only warns: ClashTwo's Two is its own R, 2, where ClashDiffer's R is 1.
EXTENDS ClashOne, ClashTwo
VARIABLE x
Init == x = R
Next == UNCHANGED x
====
