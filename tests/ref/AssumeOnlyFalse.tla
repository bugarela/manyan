---- MODULE AssumeOnlyFalse ----
\* No behavior named, an assumption false: its verdict proved as a TRUE one is.
EXTENDS Naturals
ASSUME \A n \in 1..3 : n + n > n
ASSUME \E n \in 1..3 : n * n = 2
====
