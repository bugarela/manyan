---- MODULE definition_rows_missing ----
\* As definition_rows, of an argument no row is for.
EXTENDS Integers
D(a) == 0
ASSUME D(9) = D(8)
====
CONSTANTS
  D(0) = 0
  D(1) = 5
  D(2) = 6
  D(3) = 7
