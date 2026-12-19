---- MODULE compare_infinite_set_error ----
\* make fuzz-grid: ordering a set before Nat, TLC compares them, where =
\* checks their equality.
EXTENDS Integers, TLC
ASSUME PrintT({Nat, 1..2})
====
