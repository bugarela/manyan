---- MODULE interval_member_compare_error ----
\* make fuzz-grid: as interval_compare_error, comparing members of a set.
EXTENDS Integers, TLC
ASSUME PrintT({0, 1..2})
====
